"""Actual Git merges of separate files from the current public portal, no scientific test claims."""
import copy, importlib, itertools, json, os, shutil, subprocess, tempfile
from pathlib import Path
src=importlib.import_module('portal-source');scope=importlib.import_module('portal-scope')
live=importlib.import_module('portal-live');G=src.G
meta,works,ordered,records,events=src.load(src.Disk(G));live.validate(events)
# Test the genuine current publication and research paths, not dummy repositories or proofs.
pubs=[f'publications/{k}.json' for k in ordered[:5]]
notes=[f'research-notes/records/{k}.json' for k in sorted(records) if records[k]['revisions'][-1].get('portfolio')][:10]
assert len(pubs)==5 and len(notes)>=10
pairs=list(itertools.combinations(pubs,2))+list(zip(pubs,notes[:5]))+[(notes[i],notes[i+5]) for i in range(5)]
def owns(p):
    return ('work' if p.startswith('publications/') else 'note')+'/'+Path(p).stem+'/qa-replay'
def denied(fn):
    try:fn()
    except ValueError:return
    raise AssertionError('unsafe operation accepted')
with tempfile.TemporaryDirectory(prefix='portal-parallel-real-') as tmp:
    root=Path(tmp)
    def git(*args,env=None,data=None,check=True):
        return subprocess.run(['git','-c','user.name=Portal QA','-c','user.email=portal-qa@example.invalid',*args],cwd=root,input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env,check=check)
    def out(*args,env=None,data=None):return git(*args,env=env,data=data).stdout.decode().strip()
    out('init','-q')
    allpaths=pubs+notes
    for p in allpaths:
        target=root/p;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes((G/p).read_bytes())
    out('add','--',*allpaths);tree=out('write-tree');base=out('commit-tree',tree,'-m','Actual public source baseline')
    def version(p,indent):
        # Alter serialization only. The underlying real scientific record is identical.
        raw=(json.dumps(src.read(G/p),ensure_ascii=False,indent=indent)+'\n').encode()
        assert json.loads(raw)==src.read(G/p)
        oid=out('hash-object','-w','--stdin',data=raw)
        idx=root/'alternate.index'
        idx.unlink(missing_ok=True)
        env=dict(os.environ,GIT_INDEX_FILE=str(idx))
        out('read-tree',base,env=env)
        out('update-index','--cacheinfo','100644,'+oid+','+p,env=env)
        t=out('write-tree',env=env)
        return out('commit-tree',t,'-p',base,'-m','Isolated actual source edit '+p),oid
    commits={p:version(p,4) for p in allpaths}
    for a,b in pairs:
        ca,oa=commits[a];cb,ob=commits[b]
        scope.check_paths(owns(a),[('M',a)])
        scope.check_paths(owns(b),[('M',b)])
        denied(lambda:scope.check_paths(owns(a),[('M',a),('M',b)]))
        # B is accepted first; A's stale branch must merge without removing B.
        merged=out('merge-tree','--write-tree',cb,ca).splitlines()[0]
        accepted=out('commit-tree',merged,'-p',cb,'-p',ca,'-m','Integrate both actual source files')
        assert out('rev-parse',accepted+':'+a)==oa and out('rev-parse',accepted+':'+b)==ob
        assert set(out('diff-tree','--no-commit-id','--name-only','-r',base,accepted).splitlines())=={a,b}
        assert out('merge-base',accepted,cb)==cb
        # Both release orders preserve the exact same combined tree.
        assert out('merge-tree','--write-tree',ca,cb).splitlines()[0]==merged
    # Same actual source edited divergently: fail instead of last-writer-wins.
    a=pubs[0];other,_=version(a,None)
    conflict=git('merge-tree','--write-tree',commits[a][0],other,check=False)
    assert conflict.returncode==1,conflict.stderr.decode()
    # Rehearse two independently prepared NEW publication records, using actual
    # published topic-bearing records and their exact bytes (not fictional science).
    # This isolated Git fixture is not a new public release or a real deletion.
    new_slugs=[k for k in ordered[3:] if works[k].get('topics')][:2]
    assert len(new_slugs)==2,'need two actual topic-bearing records for cumulative regression'
    new_paths=['publications/'+k+'.json' for k in new_slugs]
    full_paths=['publications/'+k+'.json' for k in ordered]
    idx=root/'cumulative.index';env=dict(os.environ,GIT_INDEX_FILE=str(idx))
    out('read-tree','--empty',env=env)
    blobs={}
    for p in full_paths:
        blobs[p]=out('hash-object','-w','--stdin',data=(G/p).read_bytes())
        if p not in new_paths:out('update-index','--add','--cacheinfo','100644,'+blobs[p]+','+p,env=env)
    initial=out('commit-tree',out('write-tree',env=env),'-m','Existing canonical publication records')
    adds=[]
    for p in new_paths:
        scope.check_paths(owns(p),[('A',p)])
        out('read-tree',initial,env=env)
        out('update-index','--add','--cacheinfo','100644,'+blobs[p]+','+p,env=env)
        adds.append(out('commit-tree',out('write-tree',env=env),'-p',initial,'-m','Add one actual publication and its topics'))
    tree1=out('merge-tree','--write-tree',*adds).splitlines()[0]
    tree2=out('merge-tree','--write-tree',*reversed(adds)).splitlines()[0]
    assert tree1==tree2
    merged=out('commit-tree',tree1,'-p',adds[0],'-p',adds[1],'-m','Both cumulative contributions')
    assert set(out('diff-tree','--no-commit-id','--name-only','-r',initial,merged).splitlines())==set(new_paths)
    for p in full_paths:assert out('rev-parse',merged+':'+p)==blobs[p],p
    # Run the real canonical materializer on the merged bytes, with actual
    # unchanged catalogue metadata and note records. Verify both projections.
    projection=root/'projection'
    (projection/'portal-source').mkdir(parents=True)
    shutil.copy2(G/'portal-source/catalogue.json',projection/'portal-source/catalogue.json')
    shutil.copytree(G/'research-notes/records',projection/'research-notes/records')
    (projection/'publications').mkdir()
    for p in full_paths:(projection/p).write_bytes(git('show',merged+':'+p).stdout)
    src.materialize(projection)
    got=src.read(projection/'research-index.json')['projects']
    assert len(got)==len(works) and {x['id']:x for x in got}=={w['catalogue']['id']:w['catalogue'] for w in works.values()}
    got_topics=src.read(projection/'tools/portal-topics.json')
    assert got_topics=={k:w['topics'] for k,w in works.items() if w['topics'] is not None}
    print('PASS actual cumulative new-publication additions in both orders:',new_slugs,'topics added',sum(len(works[k]['topics']) for k in new_slugs),'all prior records preserved')
# Check every existing record's actual scope and immutable published history.
for p in pubs+notes:
    denied(lambda:scope.check_paths(owns(p),[('D',p)]))
    denied(lambda:scope.check_paths(owns(p),[('M','docs/index.html')]))
    denied(lambda:scope.check_paths(owns(p),[('M','tools/portal-notes.json')]))
for k in records:
    b=f'note/{k}/qa-replay';scope.check_paths(b,[('M',f'research-notes/records/{k}.json')])
    scope.check_paths(b,[('A',f'research-notes/{k}/r2.md')])
    denied(lambda:scope.check_paths(b,[('M',f'research-notes/{k}/r2.md')]))
scope.check_history(events,list(reversed(events)) if all(x['revision']==1 for x in events) else events)
denied(lambda:scope.check_history(events,events[1:]))
changed=copy.deepcopy(events);changed[0]['text']['en']['result']+=' altered'
denied(lambda:scope.check_history(events,changed))
print('PASS',len(pairs),'actual parallel Git merges in both acceptance orders; same-file conflict; scope guards for',len(records),'research IDs; immutable history')

_b='portal/notes-reconcile-20261215'
_a=('M','research-notes/records/m13-k6.json')
_c=('M','research-notes/records/m12-q633.json')
scope.check_paths(_b,[_a,_c,('A','research-notes/m12-q633/r2.md')])
denied(lambda:scope.check_paths(_b,[_a,('M','publications/grid-domination-parameters.json')]))
denied(lambda:scope.check_paths(_b,[_a,('D','research-notes/records/m12-q633.json')]))
denied(lambda:scope.check_paths(_b,[_a,('M','research-notes/m13-k6/r1.md')]))
denied(lambda:scope.check_paths(_b,[_a,('A','research-notes/m12-q633/r2.md')]))
denied(lambda:scope.check_paths('portal/other-cleanup',[_a,_c]))
print('PASS coordinated closeout: per-note scopes and negative controls')

# Owner-authorized follow-up keeps the same narrow per-note scope.
scope.check_paths('portal/notes-editorial-20261215',[_a,_c,('A','research-notes/m12-q633/r2.md'),('M','tools/portal-live.py')])
denied(lambda:scope.check_paths('portal/notes-editorial-20261215',[_a,('M','publications/grid-domination-parameters.json')]))

# Exact scope of the independent task Notes correction.
_split='portal/notes-separate-20261216'
_ids=["m12-q633","m13-k5","m13-k4plus","m14-torus","m15-demand","m16-ordinary-dominator","m16-ordinary-staller","m16-total-dominator","m16-total-staller","m20-f4","m20-f5","m20-groups","m20-integer","m20-ternary-extremal","research-update-2026-12-16"]
_d=[('M','research-notes/records/'+k+'.json') for k in _ids]
scope.check_paths(_split,_d+[('A','research-notes/m12-q633/r4.md')])
denied(lambda:scope.check_paths(_split,_d[:-1]))
denied(lambda:scope.check_paths(_split,_d+[('M','docs/index.html')]))
denied(lambda:scope.check_paths(_split,_d+[('M','tools/portal-scope.py')]))
denied(lambda:scope.check_paths(_split,_d+[('A','research-notes/unrelated/r1.md')]))
denied(lambda:scope.check_paths(_split,_d+[('M','research-notes/m12-q633/r3.md')]))
denied(lambda:scope.check_paths(_split,_d+[('D','research-notes/records/m12-q633.json')]))


# Rehearse the coordinated type-only scope against actual published records.
real_types=('domination','identifying-codes','optimal-periodic-domination','permutation-matrix-representations','recursive-perforated-graphs','sierpinski-domination-games')
old_types=copy.deepcopy(works)
for k in real_types:
    r=old_types[k]['registration']
    if r.get('resource_type')=='publication':
        r['resource_type']='publication-preprint'
new_types=copy.deepcopy(old_types)
for k in real_types:new_types[k]['registration']['resource_type']='publication'
type_paths=[('M','publications/'+k+'.json') for k in real_types]
assert set(scope.type_sync_registrations(old_types,new_types,set(real_types)))==set(real_types)
scope.check_paths(scope.TYPE_SYNC,type_paths)
denied(lambda:scope.check_paths('portal/other-metadata',type_paths))
for bad in [('A','publications/myerson.json'),('M','publications/multiplicative-triple-packings.json'),('M','tools/portal-scope.py'),('M','docs/index.html')]:
    denied(lambda:scope.check_paths(scope.TYPE_SYNC,type_paths+[bad]))
for key in ('doi','title','release_url','registered_utc','concept_doi'):
    bad=copy.deepcopy(new_types);bad[real_types[0]]['registration'][key]='altered'
    denied(lambda:scope.type_sync_registrations(old_types,bad,set(real_types)))
for key in ('sha256','zenodo_checksum','size'):
    bad=copy.deepcopy(new_types);bad[real_types[0]]['registration']['assets'][0][key]='altered'
    denied(lambda:scope.type_sync_registrations(old_types,bad,set(real_types)))
for key in ('history','topics','catalogue','config'):
    bad=copy.deepcopy(new_types);bad[real_types[0]][key]=None
    denied(lambda:scope.type_sync_registrations(old_types,bad,set(real_types)))
old_unconfirmed=copy.deepcopy(old_types);old_unconfirmed[real_types[0]]['registration']['state']='draft'
denied(lambda:scope.type_sync_registrations(old_unconfirmed,new_types,set(real_types)))
print('PASS coordinated Publication type-only scope on six real registration manifests; all unrelated mutations rejected')
