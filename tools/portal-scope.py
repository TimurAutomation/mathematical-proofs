"""PR ownership guard. Scope is an operational contract, not separate GitHub identities."""
import argparse, importlib, json, re, subprocess, sys
from pathlib import Path
G=Path(__file__).resolve().parents[1]
source=importlib.import_module('portal-source')
live=importlib.import_module('portal-live')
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
    if path in GENERATED:return path=='README.md'
    if path.startswith('research-notes/') or path.startswith('publications/'):return False
    return path.startswith(('tools/','.github/','portal-source/')) or path in {'CONTRIBUTING.md','.gitignore','requirements-portal.txt'}
def delta(base,head):
    # Disable rename detection: both sides of a rename must independently satisfy ownership.
    raw=git('diff','--name-status','--no-renames','-z',base,head).decode()
    parts=raw.split('\0');return [(parts[i],parts[i+1]) for i in range(0,len(parts)-1,2)]
def check_paths(branch,changes,bootstrap=False):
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
def check(base,head,branch):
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
        for k,r in orec.items():
            require(records[k]['seed_order']==r['seed_order'],'seed order changed '+k)
        for k,w in ow.items():
            require(k in works,'removed publication '+k)
            require((works[k]['order'],works[k]['catalogue_order'])==(w['order'],w['catalogue_order']),'published order changed '+k)
            require(works[k]['config']['repo']==w['config']['repo'] and works[k]['config']['w']==w['config']['w'],'publication identity changed '+k)
            hist={r['tag']:r for r in works[k]['history']}
            require(all(hist.get(r['tag'])==r for r in w['history']),'historical release rewritten '+k)
        for k in set(works)-set(ow):require(works[k]['order']>=100 and works[k]['catalogue_order']>=100,'new work order must be >=100')
        for k in set(records)-set(orec):require(records[k]['seed_order'] is None,'new note must not claim migration order')
        if kind!='portal':require(meta==om,'global catalogue metadata changed')
    for status,path in changes:
        if status!='D' and (path.startswith('research-notes/') or path.startswith('publications/')):
            raw=git('show',head+':'+path).decode('utf8')
            require(not PRIVATE.search(raw),'private material marker in '+path)
    print('PASS ownership',branch,len(changes),'paths;',len(works),'publications;',len(events),'research revisions')
def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('--base',required=True);a.add_argument('--head',default='HEAD');a.add_argument('--branch',required=True);x=a.parse_args();check(x.base,x.head,x.branch)
if __name__=='__main__':
    try:main()
    except (ValueError,KeyError,subprocess.CalledProcessError) as e:print('BLOCKED:',e,file=sys.stderr);sys.exit(2)
