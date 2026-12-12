"""Canonical per-publication and per-research sources; legacy JSONs are projections."""
import argparse, json, re, subprocess
from pathlib import Path
G=Path(__file__).resolve().parents[1]
SLUG=re.compile(r'[a-z0-9][a-z0-9-]{0,100}')
def read(p):return json.loads(Path(p).read_bytes())
def write(p,x):
    p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
    b=(json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode()
    if not p.exists() or p.read_bytes()!=b:p.write_bytes(b)
def require(x,msg):
    if not x:raise ValueError(msg)
def slug(x):require(isinstance(x,str) and SLUG.fullmatch(x),'invalid scope id');return x
class Disk:
    def __init__(self,root):self.root=Path(root)
    def get(self,p):return read(self.root/p)
    def files(self,p):return sorted(x.relative_to(self.root).as_posix() for x in (self.root/p).glob('*.json') if x.is_file())
class Revision:
    def __init__(self,root,ref):self.root=root;self.ref=ref
    def git(self,*a):return subprocess.check_output(['git',*a],cwd=self.root)
    def get(self,p):return json.loads(self.git('show',self.ref+':'+p))
    def files(self,p):return sorted(x for x in self.git('ls-tree','-r','--name-only',self.ref,'--',p).decode().splitlines() if x.endswith('.json') and str(Path(x).parent.as_posix())==p)
def load(src):
    meta=src.get('portal-source/catalogue.json')
    works={}
    for path in src.files('publications'):
        s=slug(Path(path).stem);w=src.get(path)
        require(w['schema']=='portal-publication/v1' and w['slug']==s,'publication identity mismatch '+s)
        require(set(w)=={'schema','slug','order','catalogue_order','config','catalogue','history','registration','status','topics'},'unknown publication fields '+s)
        c=w['config'];r=w['catalogue'];require(c['repo']==r['id'] and r['landing_url'].rstrip('/').endswith('/'+s),'publication route mismatch '+s)
        require(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9-]*',c['w']) and SLUG.fullmatch(c['repo']) and type(w['order']) is int and type(w['catalogue_order']) is int,'invalid publication identity/order')
        works[s]=w
    require(works and len({w['config']['w'] for w in works.values()})==len(works) and len({w['config']['repo'] for w in works.values()})==len(works),'duplicate publication source identity')
    ordered=sorted(works,key=lambda k:(works[k]['order'],k))
    require(ordered[:3]==['myerson','domination','identifying-codes'],'legacy reader template order changed')
    require(all(works[k]['config'].get('english_only') for k in ordered[3:]),'new non-English template needs portal maintenance')
    records={};seed=[]
    for path in src.files('research-notes/records'):
        s=slug(Path(path).stem);r=src.get(path)
        require(set(r)=={'schema','id','seed_order','revisions'} and r['schema']=='portal-research/v1' and r['id']==s,'note scope mismatch '+s)
        require(r['revisions'] and all(e['id']==s and e['revision']==i+1 and e['visibility']=='published' for i,e in enumerate(r['revisions'])),'invalid note revisions '+s)
        require(r['seed_order'] is None or type(r['seed_order']) is int and r['seed_order']>=0,'invalid migration order')
        records[s]=r
        if r['seed_order'] is not None:seed.append((r['seed_order'],r['revisions'][0]))
    require(len({i for i,_ in seed})==len(seed),'duplicate migration order')
    # Preserve the exact historic seed order; independent later events have a stable total order.
    later=[e for r in records.values() for e in r['revisions'][1 if r['seed_order'] is not None else 0:]]
    later.sort(key=lambda e:(e['id'],e['revision']))
    events=[e for _,e in sorted(seed,key=lambda z:z[0])]+later
    return meta,works,ordered,records,events
def materialize(root=G):
    root=Path(root);meta,works,ordered,records,events=load(Disk(root))
    configs={s:works[s]['config'] for s in ordered}
    def projection_order(name):
        fixed=[s for s in meta.get('projection_order',{}).get(name,[]) if s in works]
        return fixed+[s for s in ordered if s not in fixed]
    legacy=meta['notes']
    write(root/'tools/portal-notes.json',{**legacy,'research':events})
    write(root/'tools/portal-release-history.json',{s:works[s]['history'] for s in projection_order('history')})
    write(root/'tools/portal-doi-registration.json',{**meta['registration'],'works':{s:works[s]['registration'] for s in projection_order('registration') if works[s]['registration'] is not None}})
    write(root/'tools/portal-research-status.json',{s:works[s]['status'] for s in projection_order('status')})
    write(root/'tools/portal-topics.json',{s:works[s]['topics'] for s in projection_order('topics') if works[s]['topics'] is not None})
    write(root/'tools/portal-english-works.json',{s:c for s,c in configs.items() if c.get('english_only')})
    catalogue={**meta['catalogue'],'projects':[works[s]['catalogue'] for s in sorted(works,key=lambda s:(works[s]['catalogue_order'],s))]}
    # The catalogue's date comes from actual publication revisions, never wall-clock build time.
    catalogue['updated']=max([catalogue['updated'],*(c['rev'] for c in configs.values())])
    write(root/'research-index.json',catalogue)
    return configs
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('--root',type=Path,default=G);x=a.parse_args()
    c=materialize(x.root);print('Materialized',len(c),'independent publication inputs')
