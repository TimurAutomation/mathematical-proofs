"""Actual Git merges of separate files from the current public portal, no scientific test claims."""
import copy, importlib, itertools, json, os, subprocess, tempfile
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
