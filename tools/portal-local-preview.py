"""Local-only catalogue overlay of one unreleased, reviewed English article.
No generated public index, release identity, source file, or Git ref is mutated.
Use the same native card/topic markup as the canonical production renderer.
"""
from pathlib import Path, PurePosixPath
from html import escape
from html.parser import HTMLParser
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlsplit, unquote
import hashlib, importlib, io, json, posixpath, re, subprocess

scope=importlib.import_module('portal-scope')
ui=importlib.import_module('portal-catalogue')
scholarly=importlib.import_module('portal-scholarly')
G=Path(__file__).resolve().parents[1]
def require(ok,msg):
    if not ok:raise ValueError(msg)
def read(p):return json.loads(Path(p).read_bytes())
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def one(s,a,b):
    require(s.count(a)==1,'native catalogue marker missing or ambiguous: '+a[:90])
    return s.replace(a,b,1)
def link(cur,target,label,attrs=''):
    u=target if target.startswith(('https://','http://','#')) else posixpath.relpath(target,posixpath.dirname(cur) or '.')
    # Preserve the fragment when the target is a relative site route.
    return '<a href="'+escape(u,quote=True)+'"'+attrs+'>'+escape(label)+'</a>'
class Page(HTMLParser):
    def __init__(self,body):
        super().__init__(convert_charrefs=True);self.ids=set();self.hrefs=[];self.feed(body)
    def handle_starttag(self,t,a):
        a=dict(a)
        if 'id' in a:
            require(a['id'] not in self.ids,'duplicate HTML id '+a['id']);self.ids.add(a['id'])
        if t=='a' and a.get('href'):self.hrefs.append(a['href'])
def prepare(record_path,base_site,reader_dir):
    path=Path(record_path).resolve();base=Path(base_site).resolve();reader=Path(reader_dir).resolve()
    record=read(path);slug=record['slug'];c=record['config']
    require(path.name==slug+'.json' and path.parent.name=='publications','use the actual scoped publication file')
    branch=subprocess.check_output(['git','-C',str(path.parent.parent),'branch','--show-current'],text=True).strip()
    require(scope.ownership(branch)==('work',slug),'record must belong to its own publication worktree')
    scope.check_article_topics(record,released=False)
    require(c.get('english_only') and c.get('tag') is None and not record['history'] and not record['registration'],'local first-version draft only; use ordinary native preview for a released version')
    require(record['catalogue']['current_publication'].get('release_status')=='draft','explicit draft state required')
    require(reader.name==slug and base.is_dir(),'reader directory must match publication slug')
    published=read(base/'research-index.json')
    require(slug not in {x['id'] for x in published['works']},'draft is already in published base')
    assets={a['name']:a for a in record['catalogue']['current_publication']['assets']}
    licenses=[n for n in ('LICENSE','LICENSE.md','LICENSING.md','THIRD-PARTY-NOTICES.md') if n in assets]
    require(bool(licenses),'local candidate requires actual license/attribution asset')
    required=set(('Article.en.pdf',c['manuscript_source'],c['reader'],*licenses))
    if 'CITATION.cff' in assets:required.add('CITATION.cff')
    for n in required:
        a=assets[n];f=reader/n
        require(f.is_file() and f.stat().st_size==a['size'] and sha(f)==a['sha256'],'draft artifact mismatch: '+n)
    require(sha(reader/'article.md')==assets[c['reader']]['sha256'],'article Markdown does not match exact reader')
    for n in ('style.css','portal.css','reading-design.css','theme-init.js','portal.js'):
        require(sha(reader.parent/n)==sha(base/n),'native preview shared asset mismatch: '+n)
    raw=(reader/c['reader']).read_text(encoding='utf-8-sig')
    title=raw.splitlines()[0].removeprefix('# ').strip();require(title and raw.startswith('# '),'reader title missing')
    doc=read(reader/'statements.json');statements={r['number']:r for r in doc['statements'] if r['language']=='en'}
    require(sorted(statements)==list(range(1,c['statement_count']+1)),'statement population mismatch')
    article=(reader/'index.html').read_text(encoding='utf-8')
    require('class="manuscript"' in article and 'class="article-nav"' in article and 'noindex,nofollow' in article,'native local reader required')
    article_page=Page(article)
    require({'results','verification','citation','materials','history','rights'}<=article_page.ids,'missing native article sections')
    require(article.count('class="result-entry"')==c['statement_count'],'rendered result count mismatch')
    refs=scholarly.reference_entries((reader/c['manuscript_source']).read_text(encoding='utf-8'),c,c['reference_count'])
    require(all(u in article_page.hrefs for r in refs for u in r['urls']),'missing reader-facing bibliography source')
    require(any(n in article_page.hrefs for n in licenses),'native local license link missing')
    allowed={'index.html',*required,'article.md','statements.json','citation.bib','metadata.jsonld','linkset.json'}
    for t in record['topics']:
        n=t['slug'];f=reader/n/'index.html';body=f.read_text(encoding='utf-8');page=Page(body)
        require('class="topic-article"' in body and 'class="topic-layout"' in body and {'context','definitions','result','proof'}<=page.ids,'native topic sections missing: '+n)
        require('<h1>'+escape(t['title'])+'</h1>' in body,'topic title mismatch: '+n)
        require(t['statement_hashes']==[hashlib.sha256(statements[i]['source_markdown'].encode()).hexdigest() for i in t['results']],'statement body mismatch: '+n)
        expected={int(p) for i in t['results'] for p in re.findall(r'Article\.en\.pdf#page=(\d+)',statements[i]['source_markdown'])}
        actual={int(m[1]) for u in page.hrefs if (m:=re.search(r'Article\.en\.pdf#page=(\d+)$',u))}
        require(expected and expected<=actual,'proof anchors mismatch: '+n)
        allowed.add(n+'/index.html')
    # Local material links are read directly from the existing preview, never copied.
    # The reviewed candidate already binds exact archive SHA. Verify length and the
    # actual file path; this route does not change or attest a new archive hash.
    for n,a in assets.items():
        if n.endswith('.zip'):
            require((reader/n).is_file() and (reader/n).stat().st_size==a['size'],'local proof archive missing or size mismatch')
            require(n in article_page.hrefs,'local proof archive link absent')
            allowed.add(n)
    require(all((reader/n).is_file() for n in allowed),'local preview file missing')
    locales=read(G/'tools/portal-locales.json');labels=read(G/'tools/portal-reading-labels.json')
    homes={}
    for lang,t in locales.items():
        cur=('' if lang=='en' else lang+'/')+'index.html'
        native=(base/cur).read_text(encoding='utf-8')
        require('<li data-work="'+slug+'">' not in native,'duplicate work card')
        nw=len(re.findall(r'<li data-work="[^"]+">',native));nt=len(re.findall(r'data-topic-work="[^"]+"',native))
        require(nw==len(published['works']) and nt>0,'native catalogue counts mismatch')
        parent=slug+'/index.html'
        rows=[(v['title'],link(cur,slug+'/'+v['slug']+'/index.html',v['title']+(' · EN' if lang!='en' else ''))) for v in record['topics']]
        topic_links='<div class="topic-links">'+''.join(link(cur,slug+'/'+v['slug']+'/index.html',v['title']+(' · EN' if lang!='en' else ''),' class="topic-link" lang="en"') for v in record['topics'])+'</div>'
        card=ui.card(slug,'<small>Local preview</small>',c['discipline'],link(cur,parent,title+(' · EN' if lang!='en' else '')),c['summary'],' '.join([link(cur,parent,t['abstract']),link(cur,parent+'#results',t['results']),link(cur,slug+'/Article.en.pdf','PDF · EN'),link(cur,parent+'#verification',t['verification'])]),ui.topic_details(labels[lang]['topics']+' · '+str(len(rows)),topic_links))
        group=ui.topic_group(slug,link(cur,parent,title),title+' '+title,rows)
        native=one(native,'<ol class="paper-list">','<ol class="paper-list">'+card)
        pattern=r'(<h2 class="sr-only" id="research-topics">.*?<span>)'+str(nt)+r'(</span></h2>)'
        native,n=re.subn(pattern,lambda m:m[1]+str(nt+len(rows))+m[2]+group,native,count=1)
        require(n==1,'native topic heading count mismatch')
        for mode,old,new in [('works',nw,nw+1),('topics',nt,nt+len(rows))]:
            pattern=r'(<button[^>]*data-catalogue-mode="'+mode+r'"[^>]*>[^<]*? · )'+str(old)+r'(</button>)'
            native,n=re.subn(pattern,lambda m:m[1]+str(new)+m[2],native,count=1)
            require(n==1,'native navigation count mismatch: '+mode)
        require(native.count('<li data-work="'+slug+'">')==1 and native.count('data-topic-work="'+slug+'"')==len(rows),'draft catalogue mapping failed')
        homes[cur]=native
    return slug,base,reader,allowed,homes,{'public_works':len(published['works']),'local_works':len(published['works'])+1,'draft_topics':len(record['topics']),'statements':len(statements),'source_commit':c['ref'],'release':None}
def serve(record_path,base_site,reader_dir,port):
    slug,base,reader,allowed,homes,receipt=prepare(record_path,base_site,reader_dir)
    require(1024<=port<=65535,'invalid local preview port')
    class Handler(SimpleHTTPRequestHandler):
        def send_head(self):
            raw=unquote(urlsplit(self.path).path)
            parts=PurePosixPath(raw).parts
            if '\\' in raw or '\0' in raw or '..' in parts or ':' in raw:
                self.send_error(404);return None
            name=raw.lstrip('/')
            if not name or name.endswith('/'):name+='index.html'
            is_draft=name.startswith(slug+'/')
            if is_draft:
                sub=name[len(slug)+1:]
                if sub not in allowed:self.send_error(404);return None
                path=(reader/sub).resolve();root=reader
            else:
                path=(base/name).resolve();root=base
                if path.is_dir():path=(path/'index.html').resolve();name+='/index.html'
            if not path.is_relative_to(root) or not path.is_file():
                self.send_error(404);return None
            if path.suffix=='.html':
                s=homes.get(name,path.read_text(encoding='utf-8'))
                # All served pages are strictly loopback previews, never indexable.
                s=re.sub(r'(<meta name="robots" content=")[^"]+(")',r'\1noindex,nofollow\2',s,count=1)
                if is_draft:
                    s=s.replace('href="https://timurautomation.github.io/mathematical-proofs/"','href="/index.html"')
                    s=re.sub(r'href="http://127\.0\.0\.1:\d+/', 'href="/',s)
                data=s.encode('utf-8');f=io.BytesIO(data);length=len(data);mime='text/html; charset=utf-8'
            else:
                f=path.open('rb');length=path.stat().st_size;mime=self.guess_type(str(path))
            self.send_response(200);self.send_header('Content-type',mime);self.send_header('Content-Length',str(length));self.send_header('X-Robots-Tag','noindex, nofollow');self.send_header('Cache-Control','no-store');self.end_headers();return f
    server=ThreadingHTTPServer(('127.0.0.1',port),Handler)
    print(json.dumps({**receipt,'url':f'http://127.0.0.1:{port}/','scope':'loopback only; actual public index unchanged'},ensure_ascii=False),flush=True)
    server.serve_forever()
