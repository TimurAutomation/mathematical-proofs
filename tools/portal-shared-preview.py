"""One loopback review site for all independently scoped article contributions.

Canonical scientific data stay in publications/SLUG.json. The local registry
contains only reviewed generations and is never part of a public Git commit.
Registration validates outside the lock; a short compare-and-swap transaction
merges one slug, verifies the combined catalogue, then replaces state.json.
"""
import argparse, contextlib, hashlib, importlib, io, json, os, re, subprocess, sys, tempfile, threading, time, html as html_lib
from datetime import date as ISODate
from html.parser import HTMLParser
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path, PurePosixPath
from urllib.parse import unquote, urlsplit

G=Path(__file__).resolve().parents[1]
source=importlib.import_module('portal-source')
scope=importlib.import_module('portal-scope')
native=importlib.import_module('portal-local-preview')
qa=importlib.import_module('portal-catalogue-qa')
integrity=importlib.import_module('portal-integrity')
ASSETS=('style.css','portal.css','reading-design.css','theme-init.js','portal.js')
TEMPLATES=('build-portal.py','portal-catalogue.py','portal-locales.json','portal-reading-labels.json','portal-scholarly.py','portal-discovery.py','portal-tex-reader.py')
BLOB_LIMIT=8*1024*1024
def require(ok,msg):
    if not ok:raise ValueError(msg)
def read(p):return json.loads(Path(p).read_bytes())
def digest(x):return hashlib.sha256(json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def git(root,*args):return subprocess.check_output(['git','-C',str(root),*args],text=True,encoding='utf8').strip()
def safe_relative(name):
    p=PurePosixPath(name)
    return bool(name) and not p.is_absolute() and not any(x in ('.','..') for x in p.parts) and not any(x in name for x in ('\\',':','\0'))
def atomic_json(path,value):
    data=(json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
    fd,tmp=tempfile.mkstemp(prefix='.state-',dir=path.parent)
    try:
        with os.fdopen(fd,'wb') as f:f.write(data);f.flush();os.fsync(f.fileno())
        os.replace(tmp,path)
    finally:
        Path(tmp).unlink(missing_ok=True)
@contextlib.contextmanager
def locked(registry):
    registry=Path(registry).resolve();registry.mkdir(parents=True,exist_ok=True)
    with (registry/'registry.lock').open('a+b') as f:
        f.seek(0,2)
        if f.tell()==0:f.write(b'\0');f.flush()
        deadline=time.monotonic()+15
        while True:
            try:
                f.seek(0)
                if os.name=='nt':
                    import msvcrt
                    msvcrt.locking(f.fileno(),msvcrt.LK_NBLCK,1)
                else:
                    import fcntl
                    fcntl.flock(f.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
                break
            except OSError:
                require(time.monotonic()<deadline,'shared preview registry busy; retry the same contribution')
                time.sleep(.025)
        try:yield registry
        finally:
            f.seek(0)
            if os.name=='nt':msvcrt.locking(f.fileno(),msvcrt.LK_UNLCK,1)
            else:fcntl.flock(f.fileno(),fcntl.LOCK_UN)
def state(registry):
    with locked(registry) as r:
        require((r/'state.json').is_file(),'initialize shared preview base first')
        return read(r/'state.json')
def token(value):return digest({k:v for k,v in value.items() if k!='token'})
def seal(value):return {**value,'token':token(value)}
def pin(registry,path,root):
    path=Path(path).resolve();root=Path(root).resolve()
    require(path.is_relative_to(root) and path.is_file(),'preview file escaped reviewed generation')
    before=path.stat()
    if before.st_size<=BLOB_LIMIT:
        data=path.read_bytes();h=hashlib.sha256(data).hexdigest()
        blobs=Path(registry)/'blobs';blobs.mkdir(parents=True,exist_ok=True);target=blobs/h
        if not target.exists():
            fd,tmp=tempfile.mkstemp(prefix='.blob-',dir=blobs)
            try:
                with os.fdopen(fd,'wb') as f:f.write(data);f.flush();os.fsync(f.fileno())
                try:os.link(tmp,target)
                except FileExistsError:pass
            finally:Path(tmp).unlink(missing_ok=True)
        require(sha(target)==h,'corrupt content-addressed preview blob')
        out={'blob':h,'size':len(data)}
    else:
        h=sha(path)
        out={'external':str(path),'sha256':h,'size':before.st_size,'mtime_ns':before.st_mtime_ns}
    after=path.stat()
    require((before.st_size,before.st_mtime_ns)==(after.st_size,after.st_mtime_ns),'reviewed source changed while registering')
    return out
def open_pin(registry,p):
    path=Path(registry)/'blobs'/p['blob'] if 'blob' in p else Path(p['external'])
    f=path.open('rb')
    try:
        s=os.fstat(f.fileno())
        require(s.st_size==p['size'] and ('blob' in p or s.st_mtime_ns==p['mtime_ns']),'pinned large material changed; restore or register a new reviewed generation')
        return f
    except BaseException:f.close();raise
def bytes_pin(registry,p):
    with open_pin(registry,p) as f:return f.read()
def pin_files(registry,root,names):
    root=Path(root).resolve();out={}
    for name in sorted(set(names)):
        require(safe_relative(name),'invalid preview route '+name)
        out[name]=pin(registry,root/name,root)
    return out

class Blocks(HTMLParser):
    """Extract whole native publication cards and topic groups, not partial HTML."""
    def __init__(self,body):
        super().__init__(convert_charrefs=False);self.body=body
        self.offsets=[0]
        for line in body.splitlines(keepends=True):self.offsets.append(self.offsets[-1]+len(line))
        self.cards={};self.groups={};self.capture=None;self.depth=0
        self.feed(body);self.close()
        require(self.capture is None and set(self.cards)==set(self.groups),'native catalogue blocks incomplete')
    def at(self):
        line,col=self.getpos();return self.offsets[line-1]+col
    def handle_starttag(self,t,attrs):
        a=dict(attrs)
        if self.capture:
            if t==self.capture[0]:self.depth+=1
        elif t=='li' and 'data-work' in a:
            self.capture=(t,self.at(),a['data-work']);self.depth=1
        elif t=='div' and 'topic-catalogue-group' in a.get('class','').split():
            self.capture=(t,self.at(),None);self.depth=1
    def handle_endtag(self,t):
        if not self.capture or t!=self.capture[0]:return
        self.depth-=1
        if self.depth:return
        _,start,key=self.capture
        end=self.body.index('>',self.at())+1
        fragment=self.body[start:end]
        if t=='li':dest=self.cards
        else:
            keys=set(re.findall(r'data-topic-work="([^"]+)"',fragment))
            require(len(keys)==1,'native topic group has ambiguous parent')
            key=next(iter(keys));dest=self.groups
        require(key not in dest,'duplicate native catalogue block '+str(key))
        dest[key]=fragment;self.capture=None
def count_topics(groups):return sum(len(re.findall(r'data-topic-work="[^"]+"',x)) for x in groups.values())
def replace_once(s,a,b):
    require(s.count(a)==1,'native catalogue marker drift');return s.replace(a,b,1)
def counts(body,nw,nt,new_w,new_t):
    p=r'(<h2 class="sr-only" id="research-topics">.*?<span>)'+str(nt)+r'(</span></h2>)'
    body,n=re.subn(p,lambda m:m[1]+str(new_t)+m[2],body,count=1)
    require(n==1,'native topic count marker drift')
    for mode,old,new in [('works',nw,new_w),('topics',nt,new_t)]:
        p=r'(<button[^>]*data-catalogue-mode="'+mode+r'"[^>]*>[^<]*? · )'+str(old)+r'(</button>)'
        body,n=re.subn(p,lambda m:m[1]+str(new)+m[2],body,count=1)
        require(n==1,'native catalogue count marker drift: '+mode)
    return body
def compose_home(body,cur,entries):
    original=Blocks(body);cards=dict(original.cards);groups=dict(original.groups)
    new=[]
    for slug,e in sorted(entries.items()):
        fragment=e['fragments'][cur]
        if slug in cards:
            body=replace_once(body,cards[slug],fragment['card'])
            body=replace_once(body,groups[slug],fragment['group'])
        else:new.append(slug)
        cards[slug]=fragment['card'];groups[slug]=fragment['group']
    if new:
        marker='<ol class="paper-list">'
        body=replace_once(body,marker,marker+''.join(cards[s] for s in new))
        p=r'(<h2 class="sr-only" id="research-topics">.*?</h2>)'
        body,n=re.subn(p,lambda m:m[1]+''.join(groups[s] for s in new),body,count=1)
        require(n==1,'native topic catalogue marker drift')
    body=counts(body,len(original.cards),count_topics(original.groups),len(cards),count_topics(groups))
    got=Blocks(body)
    require(got.cards==cards and got.groups==groups,'cumulative preview lost, duplicated or changed another contribution')
    return body,len(cards),count_topics(groups)

def check_native(root):
    root=Path(root).resolve();data=source.load(source.Disk(root))
    m=read(root/'portal-build-manifest.json');index=read(root/'docs/research-index.json')
    require(not m['formula_render_errors'],'native build has formula errors')
    integrity.run(root)
    locales=read(root/'tools/portal-locales.json')
    homes=[('' if l=='en' else l+'/')+'index.html' for l in locales]
    for cur in homes:qa.check_home(cur,(root/'docs'/cur).read_text(encoding='utf8'),data[1],m,index)
    return data,m,index,homes
def interface(root):
    return digest({**{x:sha(Path(root)/'docs'/x) for x in ASSETS},**{x:sha(Path(root)/'tools'/x) for x in TEMPLATES}})
def make_base(registry,root,ref):
    root=Path(root).resolve();data,m,index,homes=check_native(root)
    require(data==source.load(source.Revision(G,ref)),'base is not the exact accepted source revision')
    docs=root/'docs';names=[p.relative_to(docs).as_posix() for p in docs.rglob('*') if p.is_file()]
    files=pin_files(registry,docs,names)
    return seal({'commit':ref,'records':{s:digest(w) for s,w in data[1].items()},'record_files':pin_files(registry,root,['publications/'+s+'.json' for s in data[1]]),'meta':digest(data[0]),'notes':digest(data[3]),'interface':interface(root),'homes':homes,'files':files})
def own_route(name,slug):
    p=PurePosixPath(name).parts
    return bool(p) and (p[0]==slug or len(p)>1 and p[0] in ('ru','es','ja','zh-Hans','zh-Hant') and p[1]==slug)
def fragments(homes,slug):
    out={}
    for cur,html in homes.items():
        b=Blocks(html)
        require(slug in b.cards and slug in b.groups,'reviewed native catalogue does not contain '+slug)
        out[cur]={'card':b.cards[slug],'group':b.groups[slug]}
    return out
def native_entry(registry,base,slug,record,root,*,check_other=True):
    root=Path(root).resolve();data,m,index,homes=check_native(root)
    require(data[1].get(slug)==record,'native generation and own record differ')
    if check_other:
        require({s:digest(w) for s,w in data[1].items() if s!=slug}=={s:h for s,h in base['records'].items() if s!=slug},'native generation has stale/foreign publication changes; sync and rebuild')
        require(digest(data[0])==base['meta'] and digest(data[3])==base['notes'],'native generation changes shared metadata or notes')
    require(interface(root)==base['interface'],'native generation uses a different shared renderer')
    docs=root/'docs'
    # Native output is a reviewed full build; only this work's routes enter its overlay.
    names=[p.relative_to(docs).as_posix() for p in docs.rglob('*') if p.is_file() and own_route(p.relative_to(docs).as_posix(),slug)]
    require(names and all(not any(x.startswith('.') for x in PurePosixPath(n).parts) for n in names),'invalid native work route')
    fs=pin_files(registry,docs,names)
    hs={cur:(docs/cur).read_text(encoding='utf8') for cur in homes}
    return seal({'slug':slug,'record':digest(record),'base_record':base['records'].get(slug),'interface':base['interface'],'fragments':fragments(hs,slug),'files':fs,'record_file':pin(registry,root/'publications'/f'{slug}.json',root),'kind':'released-review'})
def draft_entry(registry,base,slug,record,record_path,reader,base_root):
    # Reuse the already tested exact-manuscript/reader/statement/license validator.
    # The original base is an immutable native build, not a mutable agent checkout.
    root=Path(base_root).resolve()
    require(interface(root)==base['interface'],'draft base renderer changed')
    require(source.load(source.Disk(root))[1].keys()==base['records'].keys(),'draft base source set changed')
    require({s:digest(w) for s,w in source.load(source.Disk(root))[1].items()}==base['records'],'draft base source records changed')
    for cur in base['homes']:
        require(hashlib.sha256((root/'docs'/cur).read_bytes()).hexdigest()==base['files'][cur].get('blob'),'draft base homepage changed')
    s,_,r,allowed,homes,receipt=native.prepare(record_path,root/'docs',reader)
    require(s==slug,'draft scope mismatch')
    fs={slug+'/'+n:pin(registry,r/n,r) for n in sorted(allowed)}
    for lang,overview_sha in record['config'].get('local_preview_overviews',{}).items():
        name=lang+'/'+slug+'/index.html';p=pin(registry,r.parent/name,r.parent)
        require((p.get('blob') or p.get('sha256'))==overview_sha,'localized overview hash mismatch')
        fs[name]=p
    archive={a['name']:a for a in record['catalogue']['current_publication']['assets'] if a['name'].endswith('.zip')}
    for n,a in archive.items():
        p=fs[slug+'/'+n];require((p.get('blob') or p.get('sha256'))==a['sha256'],'draft proof archive differs from reviewed hash')
    return seal({'slug':slug,'record':digest(record),'base_record':base['records'].get(slug),'interface':base['interface'],'fragments':fragments(homes,slug),'files':fs,'record_file':pin(registry,record_path,Path(record_path).parent),'kind':'draft-review'})
def scoped_record(worktree,base):
    w=Path(worktree).resolve();kind,slug=scope.ownership(git(w,'branch','--show-current'))
    require(kind=='work','shared article registration requires work/SLUG/TASK')
    require(subprocess.run(['git','-C',str(w),'merge-base','--is-ancestor',base['commit'],'HEAD']).returncode==0,'sync current shared base first')
    raw=subprocess.check_output(['git','-C',str(w),'diff','--name-status','--no-renames','-z',base['commit']],encoding='utf8').split('\0')
    changes=list(zip(raw[0:-1:2],raw[1:-1:2]))
    changes += [('A',p) for p in git(w,'ls-files','--others','--exclude-standard').splitlines() if p]
    if changes:scope.check_paths(git(w,'branch','--show-current'),changes)
    p=w/'publications'/f'{slug}.json';record=read(p)
    require(record['slug']==slug,'own publication record mismatch')
    scope.check_article_topics(record,released=bool(record['config'].get('tag')))
    if slug in base['records']:
        previous=source.Revision(w,base['commit']).get('publications/'+slug+'.json')
        require(digest(previous)==base['records'][slug],'previous article identity mismatch')
        require((previous['order'],previous['catalogue_order'],previous['config']['repo'],previous['config']['w'])==(record['order'],record['catalogue_order'],record['config']['repo'],record['config']['w']),'local review must preserve publication identity')
        require(scope.preserves_release_history(previous,record),'local review cannot rewrite published release history')
        scope.check_topic_aliases(record,previous)
    return slug,record,p

def active(s):
    out={};statuses={}
    for slug,e in sorted(s['entries'].items()):
        current=s['base']['records'].get(slug)
        if current==e['record']:statuses[slug]='accepted'
        elif current!=e['base_record']:statuses[slug]='stale-own-record'
        elif s['base']['interface']!=e['interface']:statuses[slug]='stale-renderer'
        else:out[slug]=e;statuses[slug]='review'
    return out,statuses
def effective_source(registry,s,entries):
    """Private, exact cumulative source view; never rewrite a Git checkout."""
    files=dict(s['base']['record_files'])
    expected=dict(s['base']['records'])
    for slug,e in entries.items():
        files['publications/'+slug+'.json']=e['record_file'];expected[slug]=e['record']
    require(set(files)=={'publications/'+s+'.json' for s in expected},'local source population mismatch')
    records={}
    for path,p in files.items():
        slug=PurePosixPath(path).stem;record=json.loads(bytes_pin(registry,p))
        require(record['slug']==slug and digest(record)==expected[slug],'local source identity mismatch: '+slug)
        records[slug]=record
    require(len({v['config']['repo'] for v in records.values()})==len(records),'duplicate repository identity in combined local source')
    require(len({v['config']['w'] for v in records.values()})==len(records),'duplicate work identity in combined local source')
    return files,records
def local_readme(records,entries):
    rows=['# Shared local review source index','','Local preview only. Pending changes are not published or registered DOIs.','',
          '| Work | Review state | Version | Topics | Reader | Exact source |','|---|---|---|---:|---|---|']
    for slug,w in sorted(records.items()):
        state='Local review' if slug in entries else 'Accepted base'
        version=str(w['config']['version']).replace('|','\\|').replace('\n',' ')
        rows.append('| '+slug+' | '+state+' | '+version+' | '+str(len(w.get('topics') or []))+' | [Reader](/'+slug+'/) | [JSON](/__preview/publications/'+slug+'.json) |')
    return ('\n'.join(rows)+'\n').encode('utf8')
def combined(registry,s):
    entries,statuses=active(s);homes={};size=None
    files,records=effective_source(registry,s,entries)
    for cur in s['base']['homes']:
        body=bytes_pin(registry,s['base']['files'][cur]).decode('utf8')
        home,nw,nt=compose_home(body,cur,entries)
        require(size is None or size==(nw,nt),'locale catalogue population differs')
        size=(nw,nt);homes[cur]=home
    require(size[0]==len(records),'catalogue/source publication count mismatch')
    for cur,html in homes.items():
        require(set(Blocks(html).cards)==set(records),'catalogue/source identity mismatch: '+cur)
    return homes,entries,{'epoch':s['epoch'],'base_commit':s['base']['commit'],'base_token':s['base']['token'],'publications':size[0],'topics':size[1],'entries':{slug:{'state':statuses[slug],'token':e['token'],'kind':e['kind']} for slug,e in sorted(s['entries'].items())}}
def set_base(registry,base,expected=None):
    with locked(registry) as r:
        p=r/'state.json';s=read(p) if p.exists() else {'epoch':0,'entries':{},'base':None}
        old=s['base']
        if old and old['token']==base['token']:return s
        require((old['token'] if old else None)==expected,'base changed; inspect status and explicitly select current generation')
        s={**s,'epoch':s['epoch']+1,'base':base}
        combined(r,s);atomic_json(p,s);return s
def register_entry(registry,entry,base_token,expected=None):
    with locked(registry) as r:
        p=r/'state.json';s=read(p);slug=entry['slug'];old=s['entries'].get(slug)
        require(s['base']['token']==base_token,'shared base changed during validation; sync and retry')
        require(entry['base_record']==s['base']['records'].get(slug) and entry['interface']==s['base']['interface'],'candidate was reviewed against another base')
        if old and old['token']==entry['token']:return s
        require((old['token'] if old else None)==expected,'same article already has a reviewed generation; inspect and pass its token to replace it')
        # Re-read and merge under the lock: other slugs cannot be overwritten.
        s={**s,'epoch':s['epoch']+1,'entries':{**s['entries'],slug:entry}}
        combined(r,s);atomic_json(p,s);return s
def register(registry,worktree,*,reader=None,native_root=None,base_root=None,expected=None):
    s=state(registry);base=s['base'];slug,record,p=scoped_record(worktree,base)
    if reader:
        require(base_root and not native_root and not record['config'].get('tag'),'draft reader requires exact base root and unreleased record')
        entry=draft_entry(registry,base,slug,record,p,reader,base_root)
    else:
        require(native_root and not base_root and record['config'].get('tag'),'released review requires a full native candidate build')
        entry=native_entry(registry,base,slug,record,native_root)
    require(read(p)==record,'own record changed while preparing; review again')
    return register_entry(registry,entry,base['token'],expected)

def local_html(body,epoch=None):
    body=re.sub(r'(<meta name="robots" content=")[^"]+(")',r'\1noindex,nofollow\2',body,count=1)
    body=body.replace('href="https://timurautomation.github.io/mathematical-proofs/"','href="/index.html"')
    body=re.sub(r'href="http://127\.0\.0\.1:\d+/','href="/',body)
    if epoch is not None:
        banner='<p role="status" class="summary">Local review · all registered article contributions · <a href="/__preview/README.md">Local source index</a> · <a href="/__preview/status.json">Review status</a></p>'
        body,n=re.subn(r'(<header class="home-intro">.*?</header>)',lambda m:m[1]+banner,body,count=1)
        require(n==1,'native home header drift')
        script='<script>setInterval(async()=>{try{const r=await fetch("/__preview/status.json",{cache:"no-store"});const s=await r.json();if(r.ok&&s.epoch!=='+str(epoch)+')location.reload()}catch(_){}},2500)</script>'
        body=replace_once(body,'</body>',script+'</body>')
    return body.encode('utf8')
def make_server(registry,port,presentation_ref=None,title_review_root=None):
    registry=Path(registry).resolve()
    # Optional review-only display revision. Scientific registry, source pins,
    # base interface, entry tokens and all binary payloads are unchanged.
    presentation={}
    title_review=None
    if title_review_root:
        import importlib
        title_review=importlib.import_module('portal-title-review')
        title_review_root=Path(title_review_root).resolve()
        require((title_review_root/'config.json').is_file() and (title_review_root/'index.html').is_file(),'title review configuration missing')
    presentation_id=None
    if presentation_ref:
        presentation_id=git(G,'rev-parse',presentation_ref+'^{commit}')
        original=state(registry)['base']['commit']
        require(subprocess.run(['git','-C',str(G),'merge-base','--is-ancestor',original,presentation_id]).returncode==0,'presentation must descend from current base')
        for n in ('portal.js','reading-design.css'):
            presentation[n]=subprocess.check_output(['git','-C',str(G),'show',presentation_id+':docs/'+n])

    def present_html(html,record=None):
        # The visible date is the current manuscript revision, not the first release.
        # This is presentation only; DOI/release dates remain in the exact source record.
        if record:
            current=record['catalogue']['current_publication']
            d=current.get('revision_date')
            lang_match=re.search(r'<html\b[^>]*lang="([^"]+)"',html)
            if d and lang_match:
                lang=lang_match[1];v=ISODate.fromisoformat(d)
                months={
                    'en':'January February March April May June July August September October November December'.split(),
                    'ru':'января февраля марта апреля мая июня июля августа сентября октября ноября декабря'.split(),
                    'es':'enero febrero marzo abril mayo junio julio agosto septiembre octubre noviembre diciembre'.split()
                }
                if lang in ('ja','zh-Hans','zh-Hant'):label=f'{v.year}年{v.month}月{v.day}日'
                elif lang=='es':label=f'{v.day} de {months[lang][v.month-1]} de {v.year}'
                elif lang in months:label=f'{v.day} {months[lang][v.month-1]} {v.year}'
                else:label=d
                html=re.sub(r'(<div class="paper-byline">.*?)<time datetime="[^"]+">.*?</time>',lambda m:m[1]+f'<time datetime="{d}">{html_lib.escape(label)}</time>',html,count=1,flags=re.S)
        if not presentation_id:return html
        # Apply the same cache key to composed homepages and all article/topic routes.
        html=re.sub(r'((?:src|href)="[^"]*(?:portal\.js|reading-design\.css))(?:\?[^"]*)?"',lambda m:m[1]+'?v='+presentation_id[:12]+'"',html)
        # Native details start closed before script execution. No old article body flash.
        html=re.sub(r'(<details\b[^>]*class="result-entry"[^>]*?)\sopen(?:=""|="open")?(?=[\s>])',r'\1',html)
        if 'classList.add("reader-paint-pending")' not in html:html=html.replace('</head>','<script>document.documentElement.classList.add("reader-paint-pending");window.addEventListener("load",()=>document.documentElement.classList.remove("reader-paint-pending"),{once:true});</script></head>',1)
        return html
    cache_lock=threading.Lock();cached={}
    def snapshot():
        s=state(registry)
        key=(s['epoch'],s['base']['token'],tuple(sorted((k,v['token']) for k,v in s['entries'].items())))
        with cache_lock:
            if cached.get('key')!=key:
                cached.update(key=key,data=combined(registry,s))
            return s,*cached['data']
    snapshot()
    class Handler(SimpleHTTPRequestHandler):
        def send_head(self):
            try:
                s,homes,entries,status=snapshot()
                if presentation_id:status={**status,'presentation_commit':presentation_id}
                raw=unquote(urlsplit(self.path).path);name=raw.lstrip('/')
                if name and not safe_relative(name):self.send_error(404);return None
                if title_review and (name=='__layout' or name.startswith('__layout/')):
                    # Only the explicitly configured loopback page may trigger a controlled compilation.
                    if self.headers.get('Sec-Fetch-Site') not in (None,'none','same-origin','same-site'):
                        # Deliberate external top-level navigation to the editor or fixed presets is safe;
                        # cross-site iframe/fetch/custom compilation remains disallowed.
                        top_level=self.headers.get('Sec-Fetch-Mode')=='navigate' and self.headers.get('Sec-Fetch-Dest')=='document'
                        preset=False
                        if top_level and name in ('__layout/first.pdf','__layout/full.pdf'):
                            try:
                                q=title_review.settings(title_review.urllib.parse.parse_qs(urlsplit(self.path).query,strict_parsing=True))
                                preset=q in title_review.PRESETS.values()
                            except ValueError:pass
                        if not (top_level and (name in ('__layout','__layout/','__layout/index.html','__layout/visual','__layout/visual/','__layout/visual.html') or preset)):
                            self.send_error(403);return None
                    try:data,mime=title_review.response(title_review_root,name,urlsplit(self.path).query)
                    except (ValueError,OSError,RuntimeError,AssertionError,subprocess.TimeoutExpired) as e:
                        self.send_error(400,str(e)[:300]);return None
                    f=io.BytesIO(data);length=len(data)
                elif name in presentation:
                    data=presentation[name];mime=self.guess_type(name);f=io.BytesIO(data);length=len(data)
                elif name=='__preview/status.json':
                    data=json.dumps(status,ensure_ascii=False).encode();mime='application/json';f=io.BytesIO(data);length=len(data)
                elif name=='__preview/README.md' or re.fullmatch(r'__preview/publications/[a-z0-9][a-z0-9-]{0,100}\.json',name):
                    files,records=effective_source(registry,s,entries)
                    if name.endswith('README.md'):
                        data=local_readme(records,entries);mime='text/plain; charset=utf-8'
                    else:
                        path=name.removeprefix('__preview/')
                        if path not in files:self.send_error(404);return None
                        data=bytes_pin(registry,files[path]);mime='application/json'
                    f=io.BytesIO(data);length=len(data)
                else:
                    if not name or name.endswith('/'):name+='index.html'
                    owned=next((e for slug,e in entries.items() if own_route(name,slug)),None)
                    files=owned['files'] if owned else s['base']['files']
                    if name not in files and name+'/index.html' in files:
                        self.send_response(308);self.send_header('Location',raw+'/');self.send_header('Content-Length','0');self.end_headers();return None
                    if name in homes:
                        data=local_html(present_html(homes[name]),s['epoch']);f=io.BytesIO(data);mime='text/html; charset=utf-8';length=len(data)
                    elif name in files:
                        p=files[name]
                        if name.endswith('.html'):
                            html=bytes_pin(registry,p).decode('utf8')
                            record=None
                            # Apply only on the exact article landing, not unrelated topic/evidence pages.
                            match=re.fullmatch(r'(?:(?:en|ru|es|ja|zh-Hans|zh-Hant)/)?([^/]+)/index.html',name)
                            if match:
                                _,records=effective_source(registry,s,entries)
                                record=records.get(match[1])
                            data=local_html(present_html(html,record));f=io.BytesIO(data);mime='text/html; charset=utf-8';length=len(data)
                        else:f=open_pin(registry,p);length=p['size'];mime=self.guess_type(name)
                    else:self.send_error(404);return None
                self.send_response(200);self.send_header('Content-type',mime);self.send_header('Content-Length',str(length));self.send_header('X-Robots-Tag','noindex, nofollow');self.send_header('Cache-Control','no-store');self.end_headers();return f
            except (OSError,ValueError,KeyError) as e:
                self.log_error('shared preview unavailable: %s',e);self.send_error(409,'Reviewed generation unavailable; inspect registry status');return None
    return ThreadingHTTPServer(('127.0.0.1',port),Handler)
def main(argv=None):
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('--registry',type=Path,required=True);sub=a.add_subparsers(dest='cmd',required=True)
    p=sub.add_parser('base');p.add_argument('--native-root',type=Path,required=True);p.add_argument('--expected')
    p=sub.add_parser('register');p.add_argument('--worktree',type=Path,required=True);p.add_argument('--native-root',type=Path);p.add_argument('--reader',type=Path);p.add_argument('--base-root',type=Path);p.add_argument('--expected')
    p=sub.add_parser('serve');p.add_argument('--port',type=int,default=8780);p.add_argument('--presentation-ref',help='Explicit local-only Git commit for shared reader CSS/JS review');p.add_argument('--title-review-root',type=Path,help='Explicit local-only controlled LaTeX title editor')
    sub.add_parser('status')
    x=a.parse_args(argv);r=x.registry.resolve()
    require(not r.is_relative_to(G),'local registry must be outside portal source checkout')
    if x.cmd=='base':
        ref=git(G,'rev-parse','origin/main')
        s=set_base(r,make_base(r,x.native_root,ref),x.expected)
    elif x.cmd=='register':s=register(r,x.worktree,reader=x.reader,native_root=x.native_root,base_root=x.base_root,expected=x.expected)
    elif x.cmd=='serve':
        require(1024<=x.port<=65535,'invalid local preview port')
        server=make_server(r,x.port,x.presentation_ref,x.title_review_root);print('Shared local review http://127.0.0.1:'+str(x.port)+'/',flush=True)
        try:server.serve_forever()
        finally:server.server_close()
        return
    else:s=state(r)
    print(json.dumps(combined(r,s)[2],ensure_ascii=False,indent=2),flush=True)
if __name__=='__main__':
    try:main()
    except (ValueError,OSError,subprocess.CalledProcessError,AssertionError) as e:
        print('BLOCKED:',e,file=sys.stderr);sys.exit(2)
