"""PR ownership guard. Scope is an operational contract, not separate GitHub identities."""
import argparse, importlib, json, re, subprocess, sys
from pathlib import Path
G=Path(__file__).resolve().parents[1]
source=importlib.import_module('portal-source')
live=importlib.import_module('portal-live')
TYPE_SYNC='portal/publication-native-type-sync-20261217'
TYPE_WORKS=frozenset(('domination','grid-domination-parameters','hexagonal-strip-locating-domination','identifying-codes','lattice-code-densities','myerson','optimal-periodic-domination','permutation-matrix-representations','recursive-perforated-graphs','sierpinski-domination-games'))
SLUG=r'[a-z0-9][a-z0-9-]{0,100}'
PRIVATE=re.compile(r'(?i)OptimaV2|docs[/\\]handoffs|portal-stable-evidence|original_path|queue_tags|(?:proof|note)-source\.html')
GENERATED={'research-index.json','portal-build-manifest.json','tools/portal-notes.json','tools/portal-release-history.json','tools/portal-doi-registration.json','tools/portal-research-status.json','tools/portal-topics.json','tools/portal-english-works.json','README.md','RESEARCH-INDEX.md','assets/research-overview.svg'}
def require(ok,msg):
    if not ok:raise ValueError(msg)
def git(*a):return subprocess.check_output(['git',*a],cwd=G)
def ownership(branch):
    m=re.fullmatch(r'(work|note)/('+SLUG+r')/('+SLUG+r')',branch)
    if m:return m[1],m[2]
    m=re.fullmatch(r'portal/('+SLUG+r')',branch)
    if m:return 'portal',m[1]
    raise ValueError('use work/SLUG/TASK, note/ID/TASK, or portal/TASK')
def allowed(kind,slug,path,status,bootstrap=False):
    if kind=='work':return path==f'publications/{slug}.json' and status in ('A','M')
    if kind=='note':
        return (path==f'research-notes/records/{slug}.json' and status in ('A','M')) or (re.fullmatch(r'research-notes/'+re.escape(slug)+r'/r[1-9]\d*\.md',path) is not None and status=='A')
    if path.startswith('docs/'):
        return path in {'docs/portal.css','docs/portal.js','docs/reading-design.css','docs/style.css','docs/theme-init.js','docs/.nojekyll'} or (bootstrap and path in {'docs/sitemap.xml','docs/topics.json'})
    if bootstrap and (path.startswith('publications/') or path.startswith('research-notes/records/') or path in GENERATED):return status in ('A','M')
    if path in GENERATED:return path in {'README.md','RESEARCH-INDEX.md'}
    if path.startswith('research-notes/') or path.startswith('publications/'):return False
    return path.startswith(('tools/','.github/','portal-source/')) or path in {'CONTRIBUTING.md','.gitignore','requirements-portal.txt'}
def delta(base,head):
    # Disable rename detection: both sides of a rename must independently satisfy ownership.
    raw=git('diff','--name-status','--no-renames','-z',base,head).decode()
    parts=raw.split('\0');return [(parts[i],parts[i+1]) for i in range(0,len(parts)-1,2)]
def check_paths(branch,changes,bootstrap=False):
    if branch==TYPE_SYNC:
        permitted={'publications/'+s+'.json' for s in TYPE_WORKS}
        require(not bootstrap and bool(changes) and len({p for _,p in changes})==len(changes),'empty, duplicate, or bootstrap publication type sync')
        require(all(s=='M' and p in permitted for s,p in changes),'publication type sync may modify only existing assigned work manifests')
        return 'portal',branch.split('/',1)[1]
    # Scoped editorial split of the 16 December Notes issue. Each subject
    # retains the single-note scope checks and append-only history checks.
    if branch=='portal/notes-separate-20261216':
        expected=set(["m12-q633","m13-k5","m13-k4plus","m14-torus","m15-demand","m16-ordinary-dominator","m16-ordinary-staller","m16-total-dominator","m16-total-staller","m20-f4","m20-f5","m20-groups","m20-integer","m20-ternary-extremal","research-update-2026-12-16"])
        groups={}
        require(not bootstrap and bool(changes),'invalid per-task Notes release')
        for status,path in changes:
            m=re.fullmatch(r'research-notes/(?:records/('+SLUG+r')\.json|('+SLUG+r')/r[1-9]\d*\.md)',path)
            require(m is not None,'per-task Notes out-of-scope '+path)
            k=m[1] or m[2]
            require(k in expected,'unassigned per-task note '+k)
            groups.setdefault(k,[]).append((status,path))
        require(set(groups)==expected,'incomplete per-task Notes release')
        for k,rows in groups.items():
            require(any(path==f'research-notes/records/{k}.json' for _,path in rows),'missing scoped note record '+k)
            check_paths(f'note/{k}/separate-20261216',rows)
        return 'portal',branch.split('/',1)[1]
    # Owner-requested coordinated Notes closeout of 2026-12-15. Reuse the
    # ordinary single-note scope checks independently for every affected ID.
    # No release, catalogue, generated page, old source, or deletion is allowed.
    if branch in ('portal/notes-reconcile-20261215','portal/notes-editorial-20261215'):
        require(not bootstrap and bool(changes),'invalid coordinated closeout')
        groups={}
        for status,path in changes:
            if path in {'tools/portal-scope.py','tools/portal-parallel-qa.py','tools/build-portal.py'} or (branch=='portal/notes-editorial-20261215' and path=='tools/portal-live.py'):
                require(status=='M','invalid coordinated validation change')
                continue
            m=re.fullmatch(r'research-notes/(?:records/('+SLUG+r')\.json|('+SLUG+r')/r[1-9]\d*\.md)',path)
            require(m is not None,'coordinated closeout out-of-scope '+path)
            k=m[1] or m[2];groups.setdefault(k,[]).append((status,path))
        require(bool(groups),'no coordinated note records')
        for k,rows in groups.items():
            require(any(path==f'research-notes/records/{k}.json' for _,path in rows),'missing scoped note record '+k)
            check_paths(f'note/{k}/reconcile-20261215',rows)
        return 'portal',branch.split('/',1)[1]
    kind,slug=ownership(branch)
    require(bool(changes),'empty change')
    for status,path in changes:
        require(status in ('A','M','D') and allowed(kind,slug,path,status,bootstrap),f'{branch}: out-of-scope {status} {path}')
    return kind,slug
def check_history(old,new):
    old_rows={};new_rows={}
    for e in old:old_rows.setdefault(e['id'],[]).append(e)
    for e in new:new_rows.setdefault(e['id'],[]).append(e)
    for k,rows in old_rows.items():require(new_rows.get(k,[])[:len(rows)]==rows,'published history rewritten: '+k)
def preserves_release_history(previous,work):
    """Allow only exact relocation of the already verified current registration
    into the predecessor's history row when changing current release."""
    hist={r['tag']:r for r in work['history']}
    for row in previous['history']:
        got=hist.get(row['tag'])
        expected=dict(row)
        reg=previous.get('registration')
        if reg and row['tag']==previous['config'].get('tag') and work['config'].get('tag')!=row['tag']:
            if 'registration' in expected and expected['registration']!=reg:return False
            expected['registration']=reg
        if got!=expected:return False
    return True
def check_topic_aliases(work,previous=None):
    k=work['slug'];topics={t['slug'] for t in (work.get('topics') or [])}
    aliases=work['config'].get('topic_aliases',{})
    require(isinstance(aliases,dict),k+': invalid topic aliases')
    for old,new in aliases.items():
        require(re.fullmatch(SLUG,old) and old not in topics and new in topics,k+': alias must directly target current topic')
    if previous:
        routes={t['slug'] for t in (previous.get('topics') or [])}|set(previous['config'].get('topic_aliases',{}))
        require(routes<=topics|set(aliases),k+': previously published topic route removed')
    return aliases
def check_article_topics(work,*,released=True):
    """Check the actual article contribution, not a local HTML screenshot.
    Scientific grouping and PDF correspondence remain a substantive review.
    The build independently compares exact statement bodies and page anchors."""
    c=work['config'];k=work['slug'];topics=work.get('topics')
    require(isinstance(topics,list) and bool(topics),k+': actual topic records required')
    count=c.get('statement_count')
    require(type(count) is int and count>0,k+': positive exact reader statement count required')
    require(isinstance(c.get('topic_definitions'),str) and c['topic_definitions'].strip(),k+': manuscript-derived topic definitions required')
    require(isinstance(c.get('reader'),str) and c['reader'].strip(),k+': exact reader path required')
    require(re.fullmatch(r'[a-f0-9]{40}',c.get('ref') or ''),k+': exact reader source commit required')
    if released:require(isinstance(c.get('tag'),str) and bool(c['tag']),k+': real release tag required before public PR')
    ids=set();names=set();seen=[]
    for t in topics:
        s=t.get('slug');name=t.get('title');context=t.get('context')
        require(isinstance(s,str) and re.fullmatch(SLUG,s) and s not in ids,k+': duplicate or invalid topic slug')
        require(isinstance(name,str) and name.strip() and ' '.join(name.split()).casefold() not in names,k+': duplicate or empty topic title')
        require(isinstance(context,str) and context.strip(),k+'/'+s+': empty mathematical context')
        ids.add(s);names.add(' '.join(name.split()).casefold())
        require((t.get('source_commit'),t.get('source_tag'))==(c['ref'],c.get('tag')),k+'/'+s+': changed source pin')
        nums=t.get('results');hashes=t.get('statement_hashes')
        require(isinstance(nums,list) and nums and all(type(n) is int and 1<=n<=count for n in nums),k+'/'+s+': invalid statement numbers')
        require(isinstance(hashes,list) and len(hashes)==len(nums) and all(isinstance(h,str) and re.fullmatch(r'[a-f0-9]{64}',h) for h in hashes),k+'/'+s+': statement hashes required')
        seen.extend(nums)
    require(sorted(seen)==list(range(1,count+1)),k+': every primary statement must occur in exactly one topic')
    check_topic_aliases(work)
    return len(topics),count
def type_sync_registrations(before,after,paths):
    # This coordinated scope is not a general metadata editor. Exact equality
    # after removing one field protects titles, DOI, releases, assets, and history.
    require(bool(paths),'empty publication type sync')
    require(set(before)==set(after),'publication type sync changed population')
    require({k for k in before if before[k]!=after[k]}==paths,'unscoped or no-op publication type sync')
    result={}
    for slug in sorted(paths):
        require(slug in TYPE_WORKS and before[slug]['slug']==after[slug]['slug']==slug,'invalid publication type sync target')
        a=before[slug];b=after[slug];old=a.get('registration');new=b.get('registration')
        require(isinstance(old,dict) and isinstance(new,dict) and old.get('state')=='findable' and old.get('registered_utc'),'requires existing confirmed registration: '+slug)
        require(old.get('resource_type','publication-preprint')=='publication-preprint' and new.get('resource_type')=='publication','only Preprint to Publication is in scope: '+slug)
        require({**a,'registration':{**old,'resource_type':'publication'}}==b,'non-type metadata changed: '+slug)
        result[slug]=new
    return result

def check(base,head,branch,verify_native=False):
    before=source.Revision(G,base);after=source.Revision(G,head)
    bootstrap='portal-source/catalogue.json' not in before.files('portal-source')
    require(not bootstrap or branch=='portal/parallel-integration-20261212','only initial migration may bootstrap')
    changes=delta(base,head);kind,slug=check_paths(branch,changes,bootstrap)
    meta,works,_,records,events=source.load(after)
    live.validate(events)
    if bootstrap:
        old=before.get('tools/portal-notes.json')['research']
        require(events==old,'migration must preserve exact published notes')
    else:
        om,ow,_,orec,old=source.load(before)
        check_history(old,events)
        if branch==TYPE_SYNC:
            require((meta,records,events)==(om,orec,old),'publication type sync changed catalogue or notes')
            regs=type_sync_registrations(ow,works,{Path(p).stem for _,p in changes})
            if verify_native:
                importlib.import_module('portal-native-type-sync').verify(regs)
        for k,r in orec.items():
            require(records[k]['seed_order']==r['seed_order'],'seed order changed '+k)
        for k,w in ow.items():
            require(k in works,'removed publication '+k)
            require((works[k]['order'],works[k]['catalogue_order'])==(w['order'],w['catalogue_order']),'published order changed '+k)
            require(works[k]['config']['repo']==w['config']['repo'] and works[k]['config']['w']==w['config']['w'],'publication identity changed '+k)
            require(preserves_release_history(w,works[k]),'historical release rewritten '+k)
            if works[k]!=w:check_topic_aliases(works[k],w)
        for k in set(works)-set(ow):
            require(works[k]['order']>=100 and works[k]['catalogue_order']>=100,'new work order must be >=100')
            check_article_topics(works[k])
        # Newly recorded archive-first timestamps must come from the public DOI
        # and Zenodo record, not from a private draft or its file mtime.
        archive_changes={}
        for k,w in works.items():
            current=w.get('registration') or {}
            previous=(ow[k].get('registration') or {}) if k in ow else {}
            if 'archive_published_at' in current and (current!=previous or k not in ow or w['config']['public']!=ow[k]['config']['public']):
                scholarly=importlib.import_module('portal-scholarly')
                scholarly.first_work_time({**w['config'],'slug':k,'registration':current},w['history'])
                archive_changes[k]=current
        if verify_native and archive_changes:
            importlib.import_module('portal-native-type-sync').verify(archive_changes)
        # Do not impose new scientific edits on unrelated legacy metadata-only changes.
        for k,w in ow.items():
            c=works[k]['config'];previous=w['config']
            if (c.get('ref'),c.get('tag'),works[k].get('topics'))!=(previous.get('ref'),previous.get('tag'),w.get('topics')):
                check_article_topics(works[k])
        for k in set(records)-set(orec):require(records[k]['seed_order'] is None,'new note must not claim migration order')
        if kind!='portal':require(meta==om,'global catalogue metadata changed')
    # Root Markdown sources are stable navigation templates, not a second
    # mutable catalogue. Only the native build fills their generated blocks.
    if not bootstrap:
        nav={'README.md':{'current-publications':'[Current cumulative publication table](https://timurautomation.github.io/mathematical-proofs/repository-index.md)','current-summaries':'[Current abstracts and results](https://timurautomation.github.io/mathematical-proofs/repository-index.md)'},'RESEARCH-INDEX.md':{'current-publications':'[Current version and DOI index](https://timurautomation.github.io/mathematical-proofs/repository-references.md)'}}
        for path,blocks in nav.items():
            raw=git('show',head+':'+path).decode('utf8')
            for name,expected in blocks.items():
                a='<!-- '+name+':start -->';b='<!-- '+name+':end -->'
                require(raw.count(a)==raw.count(b)==1 and raw.split(a,1)[1].split(b,1)[0].strip()==expected,'committed catalogue navigation drift: '+path)
    for status,path in changes:
        if status!='D' and (path.startswith('research-notes/') or path.startswith('publications/')):
            raw=git('show',head+':'+path).decode('utf8')
            require(not PRIVATE.search(raw),'private material marker in '+path)
    print('PASS ownership',branch,len(changes),'paths;',len(works),'publications;',len(events),'research revisions')
def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('--base',required=True);a.add_argument('--head',default='HEAD');a.add_argument('--branch',required=True);a.add_argument('--verify-native',action='store_true');x=a.parse_args();check(x.base,x.head,x.branch,x.verify_native)
if __name__=='__main__':
    try:main()
    except (ValueError,KeyError,subprocess.CalledProcessError) as e:print('BLOCKED:',e,file=sys.stderr);sys.exit(2)
