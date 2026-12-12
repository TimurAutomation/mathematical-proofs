"""One isolated branch per public contribution. Private research stays local."""
import argparse, ast, importlib, json, os, shutil, subprocess, sys, tempfile, zipfile
from pathlib import Path
G=Path(__file__).resolve().parents[1]
scope=importlib.import_module('portal-scope')
def git(*a,capture=True):
    return subprocess.check_output(['git',*a],cwd=G,text=True,encoding='utf8').strip() if capture else subprocess.run(['git',*a],cwd=G,check=True)
def require(x,msg):
    if not x:raise ValueError(msg)
def branch():return git('branch','--show-current')
def clean():require(not git('status','--porcelain'),'working tree is not clean; commit only your reviewed files first')
def syncbase():git('fetch','--no-tags','origin','main',capture=False);return git('rev-parse','origin/main')
def ahead(base):require(subprocess.run(['git','merge-base','--is-ancestor',base,'HEAD'],cwd=G).returncode==0,'main advanced; run sync before submit')
def preview(output,inputs):
    # Preview the actual committed + uncommitted own data, never overwrite a shared checkout.
    output=output.resolve();require(not output.exists() and not output.is_relative_to(G),'choose a new path outside this checkout')
    b=branch();kind,slug=scope.ownership(b);base=git('merge-base','HEAD','origin/main')
    dirty=subprocess.check_output(['git','diff','--name-status','--no-renames','-z',base],cwd=G).decode().split('\0')
    changes=list(zip(dirty[0:-1:2],dirty[1:-1:2]))
    changes += [('A',p) for p in git('ls-files','--others','--exclude-standard').splitlines() if p]
    scope.check_paths(b,changes)
    output.mkdir(parents=True)
    with tempfile.TemporaryDirectory() as t:
        z=Path(t)/'head.zip';subprocess.run(['git','archive','--format=zip','-o',str(z),'HEAD'],cwd=G,check=True)
        with zipfile.ZipFile(z) as f:f.extractall(output)
    for status,p in changes:
        src=G/p;dst=output/p
        if status=='D':dst.unlink(missing_ok=True)
        elif src.is_file():dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst)
    cmd=[sys.executable,'-B',str(output/'tools/build-portal.py'),'--hydrate','--inputs',str(inputs.resolve()),'--source-root',str(output/'unused-source-root'),'--indexing-profile','preview']
    subprocess.run([sys.executable,'-B',str(output/'tools/portal-bootstrap.py'),'--inputs',str(inputs.resolve())],check=True)
    subprocess.run(cmd,check=True)
    print('PREVIEW',output/'docs','(serve locally; never commit this tree)')
def import_work(candidate,apply):
    kind,k=scope.ownership(branch());require(kind=='work','import-work requires a work branch')
    source=scope.source;candidate=candidate.resolve();target=G/'publications'/f'{k}.json'
    old=source.read(target) if target.exists() else None
    if (candidate/'publications'/f'{k}.json').is_file():new=source.read(candidate/'publications'/f'{k}.json')
    else:
        rd=lambda name:source.read(candidate/name)
        t=ast.parse((candidate/'tools/build-portal.py').read_text(encoding='utf8'))
        cfg=next((ast.literal_eval(n.value) for n in t.body if isinstance(n,ast.Assign) and any(isinstance(v,ast.Name) and v.id=='C' for v in n.targets)),{})
        cfg.update(rd('tools/portal-english-works.json'))
        c=cfg[k];idx=rd('research-index.json')
        row=next(v for v in idx['projects'] if v['id']==c['repo'])
        new=dict(schema='portal-publication/v1',slug=k,order=old['order'] if old else 100,catalogue_order=old['catalogue_order'] if old else 100,config=c,catalogue=row,history=rd('tools/portal-release-history.json')[k],registration=rd('tools/portal-doi-registration.json')['works'].get(k),status=rd('tools/portal-research-status.json')[k],topics=rd('tools/portal-topics.json').get(k))
    new=json.loads(json.dumps(new)) # normalize legacy literal tuples to the JSON representation
    require(new['slug']==k and new['schema']=='portal-publication/v1','wrong publication bundle')
    require(not scope.PRIVATE.search(json.dumps(new,ensure_ascii=False)),'private marker in candidate')
    if old:
        require((new['order'],new['catalogue_order'])==(old['order'],old['catalogue_order']),'changed publication order')
        history={x['tag']:x for x in new['history']}
        require(all(history.get(x['tag'])==x for x in old['history']),'candidate loses or changes accepted release history')
        require(new['config']['repo']==old['config']['repo'],'publication identity changed')
    print('WORK',k,'current',old['config']['version'] if old else '-', 'candidate',new['config']['version'],'changed',new!=old)
    if apply:source.write(target,new)
def append_note(input_file,apply):
    kind,k=scope.ownership(branch());require(kind=='note','append-note requires a note branch')
    source=scope.source;meta,works,_,records,events=source.load(source.Disk(G))
    e=source.read(input_file);r=records.get(k,dict(schema='portal-research/v1',id=k,seed_order=None,revisions=[]))
    require(e['id']==k and e['revision']==len(r['revisions'])+1 and e['visibility']=='published','wrong ID, stale revision, or nonpublic input')
    require(not scope.PRIVATE.search(json.dumps(e,ensure_ascii=False)),'private marker in note')
    scope.live.validate(events+[e])
    print('NOTE',k,'public revision',e['revision'])
    if apply:
        r['revisions'].append(e);source.write(G/'research-notes/records'/f'{k}.json',r)

def main():
    if len(sys.argv)>1 and sys.argv[1]=='shared-preview':
        importlib.import_module('portal-shared-preview').main(sys.argv[2:]);return
    a=argparse.ArgumentParser(description=__doc__);sub=a.add_subparsers(dest='cmd',required=True)
    p=sub.add_parser('start');p.add_argument('kind',choices=['work','note']);p.add_argument('id');p.add_argument('task');p.add_argument('--path',type=Path,required=True)
    sub.add_parser('sync');sub.add_parser('check')
    p=sub.add_parser('import-work');p.add_argument('candidate',type=Path);p.add_argument('--apply',action='store_true')
    p=sub.add_parser('append-note');p.add_argument('input',type=Path);p.add_argument('--apply',action='store_true')
    p=sub.add_parser('preview');p.add_argument('--output',type=Path);p.add_argument('--inputs',type=Path)
    p.add_argument('--local-record',type=Path,help='actual unreleased scoped publication record, loopback-only preview')
    p.add_argument('--base-site',type=Path,help='existing native built catalogue docs')
    p.add_argument('--local-reader',type=Path,help='reviewed native local article/topic directory')
    p.add_argument('--listen-port',type=int,default=8770)
    p=sub.add_parser('submit');p.add_argument('--approved',action='store_true');p.add_argument('--title',required=True)
    x=a.parse_args()
    if x.cmd=='start':
        b=f'{x.kind}/{x.id}/{x.task}';scope.ownership(b);base=syncbase()
        require(not x.path.exists(),'worktree path already exists');git('worktree','add','-b',b,str(x.path.resolve()),base,capture=False);print(b,base);return
    if x.cmd=='preview':
        if x.local_record:
            require(x.base_site and x.local_reader and not x.output and not x.inputs,'local catalogue preview requires --local-record, --base-site and --local-reader only')
            importlib.import_module('portal-local-preview').serve(x.local_record,x.base_site,x.local_reader,x.listen_port)
        else:
            require(x.output and x.inputs and not x.base_site and not x.local_reader,'ordinary preview requires --output and --inputs')
            preview(x.output,x.inputs)
        return
    if x.cmd=='import-work':import_work(x.candidate,x.apply);return
    if x.cmd=='append-note':append_note(x.input,x.apply);return
    b=branch();scope.ownership(b);clean();base=syncbase()
    if x.cmd=='sync':
        git('merge','--no-edit',base,capture=False);print('SYNC',git('rev-parse','HEAD'));return
    ahead(base);scope.check(base,'HEAD',b)
    if x.cmd=='check':return
    require(x.approved,'only owner-authorized public content may be submitted')
    head=git('rev-parse','HEAD');git('push','origin',head+':refs/heads/'+b,capture=False)
    require(git('ls-remote','origin','refs/heads/'+b).split()[0]==head,'remote readback mismatch')
    r=subprocess.run(['gh','pr','view',b,'--json','url,state'],cwd=G,capture_output=True,text=True)
    if r.returncode==0:print(r.stdout.strip())
    else:subprocess.run(['gh','pr','create','--base','main','--head',b,'--title',x.title,'--body','Owner-authorized scoped public contribution. CI validates current combined site; no generated site files included.'],cwd=G,check=True)
if __name__=='__main__':
    try:main()
    except (ValueError,subprocess.CalledProcessError) as e:print('BLOCKED:',e,file=sys.stderr);sys.exit(2)
