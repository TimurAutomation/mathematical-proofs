from pathlib import Path
import json,re,subprocess,urllib.parse,urllib.request,urllib.error,concurrent.futures,collections
G=Path(__file__).resolve().parents[1];out=Path(__import__('os').environ['PORTAL_QA_OUT'])/'portal-external-qa' if __import__('os').environ.get('PORTAL_QA_OUT') else G.parent.parent/'portal-final-critic-qa';out.mkdir(exist_ok=True)
from html.parser import HTMLParser
class P(HTMLParser):
 def __init__(self):super().__init__();self.a=[]
 def handle_starttag(self,t,attrs):
  a=dict(attrs)
  if t=='a' and a.get('href','').startswith(('https://','http://')):self.a.append(a['href'])
m=json.loads((G/'portal-build-manifest.json').read_text(encoding='utf8'));urls={}
for n in m['generated_pages']:
 p=P();p.feed((G/'docs'/n).read_text(encoding='utf8'))
 for a in p.a:urls.setdefault(a.split('#')[0],set()).add(n)
# Include the actual root portfolio catalogue, not only generated article pages.
for name in ('README.md','RESEARCH-INDEX.md'):
 for u in re.findall(r'\]\((https?://[^)\s]+)\)',(G/name).read_text(encoding='utf8')):
  urls.setdefault(u.split('#')[0],set()).add(name)
registered=json.loads((G/'tools/portal-doi-registration.json').read_text(encoding='utf8'))['works']
identities={}
for d in registered.values():
 identities[d['doi_url']]={'status':'REGISTRY_VERIFIED','method':'verified DataCite version identity and exact release asset matching','doi':d['doi'],'registered_utc':d['registered_utc']}
 identities['https://doi.org/'+d['concept_doi']]={'status':'REGISTRY_VERIFIED','method':'confirmed IsVersionOf relationship in registered DataCite version record','doi':d['concept_doi']}
def own_scope(u):
 v=urllib.parse.urlsplit(u);parts=v.path.casefold().strip('/').split('/')
 return v.hostname=='timurautomation.github.io' or v.hostname in ('github.com','raw.githubusercontent.com','codeload.github.com') and parts[0]=='timurautomation' or u in identities
def gh(endpoint):
 r=subprocess.run(['gh','api',endpoint],capture_output=True,timeout=18)
 if r.returncode:return None,r.stderr.decode('utf8','replace')[-350:]
 return json.loads(r.stdout),''
def http(u):
 # A check of our own PDF/DOI must not become a public page visit or download.
 if u in identities:return identities[u]
 v=urllib.parse.urlsplit(u)
 if v.hostname=='timurautomation.github.io':
  prefix='/mathematical-proofs/'
  if not v.path.startswith(prefix):return {'status':'UNCONFIRMED','method':'own public site outside candidate'}
  local=(G/'docs'/urllib.parse.unquote(v.path[len(prefix):])).resolve()
  if not local.is_relative_to((G/'docs').resolve()):return {'status':'NOT_FOUND','method':'invalid local route'}
  if local.is_dir():local=local/'index.html'
  return {'status':'LOCAL_CANDIDATE_VERIFIED' if local.is_file() else 'NOT_FOUND','method':'exact local site route; not a new public readback'}
 if own_scope(u):return {'status':'UNCONFIRMED','method':'own GitHub metadata unavailable; no binary/page fallback'}
 try:
  req=urllib.request.Request(u,headers={'User-Agent':'Mozilla/5.0 (compatible; AcademicLinkCheck/1.0)','Accept':'text/html,application/pdf,*/*','Range':'bytes=0-2047'})
  with urllib.request.urlopen(req,timeout=12) as r:
   sample=r.read(2048);return {'status':'PASS','http':r.status,'final':r.url}
 except urllib.error.HTTPError as e:
  result={'status':'NOT_FOUND' if e.code in (404,410) else 'UNCONFIRMED','http':e.code,'final':e.url}
  expected={
   '10.2307/2589146':('10.1080/00029890.1999.12005064','Marriage, Magic, and Solitaire',['Leep','Myerson']),
   '10.3233/FI-242186':('10.3233/fi-242186','Finding Codes on Infinite Grids Automatically',['Salo','Törmä']),
   '10.1080/03081087.2017.1356260':('10.1080/03081087.2017.1356260','Combinatorial properties of integer matrices and integer matrices mod k',['Brualdi','Meyer']),
   '10.1080/03081087.2018.1538314':('10.1080/03081087.2018.1538314','Corrigendum: Combinatorial properties of integer matrices and integer matrices mod k',['Brualdi','Meyer']),
   '10.1137/11082574':('10.1137/11082574','The Domination Number of Grids',['Gonçalves','Pinlou','Rao','Thomassé'])
  }
  doi=urllib.parse.urlsplit(u).path.lstrip('/')
  if urllib.parse.urlsplit(u).netloc=='doi.org' and doi in expected and e.code in (401,403,429):
   try:
    req=urllib.request.Request('https://api.crossref.org/works/'+doi,headers={'User-Agent':'AcademicLinkCheck/1.0'})
    with urllib.request.urlopen(req,timeout=12) as r:x=json.load(r)['message']
    identity,title,families=expected[doi]
    if x['DOI'].lower()==identity.lower() and re.sub(r'\s+',' ',re.sub(r'<[^>]+>','',x['title'][0])).strip()==title and [a['family'] for a in x['author']]==families:
     result.update(status='REGISTRY_VERIFIED',doi=x['DOI'],title=title,authors=families,method='Crossref exact bibliographic identity; publisher body not accessible to automated check')
   except Exception as ex:result['registry_error']=str(ex)[:250]
  return result
 except Exception as e:return {'status':'UNCONFIRMED','error':str(e)[:250]}
groups=collections.defaultdict(list);direct=[]
for u in sorted(urls):
 v=urllib.parse.urlsplit(u);parts=v.path.strip('/').split('/')
 if v.netloc=='github.com' and len(parts)>=2:
  repo='/'.join(parts[:2]);tail=parts[2:]
  if len(tail)>=3 and tail[0] in ('blob','tree'):
   groups[('tree',repo,tail[1])].append((u,tail[0],urllib.parse.unquote('/'.join(tail[2:]))));continue
  if len(tail)>=3 and tail[:2] in (['releases','tag'],['releases','download']):
   groups[('release',repo,tail[2])].append((u,tail[1],urllib.parse.unquote('/'.join(tail[3:]))));continue
  if len(tail)==2 and tail[0]=='pull' and tail[1].isdigit():
   groups[('pull',repo,tail[1])].append((u,'pull',''));continue
  if not tail:
   groups[('repo',repo,'')].append((u,'repo',''));continue
 direct.append(u)
def group(job):
 (kind,repo,ref),rows=job;prefix='repos/'+repo
 endpoint={'tree':prefix+'/git/trees/'+ref+'?recursive=1','release':prefix+'/releases/tags/'+ref,'pull':prefix+'/pulls/'+ref,'repo':prefix}[kind]
 try:j,err=gh(endpoint)
 except Exception as e:j=None;err=str(e)
 result=[]
 for u,sub,path in rows:
  if j is None:
   a=http(u);a['api_error']=err;result.append((u,a));continue
  if kind=='tree':
   expected='blob' if sub=='blob' else 'tree'
   valid=any(e['path']==path and e['type']==expected for e in j['tree']) and not j['truncated']
  elif kind=='release':
   valid=not j['draft'] and (sub=='tag' or any(a['name']==path for a in j['assets']))
  elif kind=='repo':valid=not j.get('private')
  else:valid=j.get('number')==int(ref)
  result.append((u,{'status':'PASS' if valid else 'NOT_FOUND','method':'GitHub API exact object','endpoint':endpoint}))
 return result
print('Unique external',len(urls),'GitHub groups',len(groups),'HTTP targets',len(direct),flush=True)
rows={};reused=0
baseline=__import__('os').environ.get('PORTAL_EXTERNAL_BASELINE')
if baseline:
 previous=json.loads(Path(baseline).read_bytes())['urls']
 for u in urls:
  if own_scope(u):continue
  if previous.get(u,{}).get('status') in ('PASS','REGISTRY_VERIFIED'):
   rows[u]={**previous[u],'evidence_reused':True};reused+=1
 for k in list(groups):
  groups[k]=[r for r in groups[k] if r[0] not in rows]
  if not groups[k]:del groups[k]
 direct=[u for u in direct if u not in rows]
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
 jobs={pool.submit(group,x):'group' for x in groups.items()}
 jobs.update({pool.submit(http,u):u for u in direct})
 for f in concurrent.futures.as_completed(jobs):
  k=jobs[f]
  try:
   if k=='group':rows.update(f.result())
   else:rows[k]=f.result()
  except Exception as e:
   if k!='group':rows[k]={'status':'UNCONFIRMED','error':str(e)}
   else:print('group failure',str(e),flush=True)
for u in urls:
 if u not in rows:rows[u]={'status':'UNCONFIRMED','error':'group did not return'}
counts=collections.Counter(x['status'] for x in rows.values())
print('RESULT',dict(counts),'reused unchanged external evidence',reused,flush=True)
for u,x in rows.items():
 if x['status'] not in ('PASS','REGISTRY_VERIFIED','LOCAL_CANDIDATE_VERIFIED'):print(u,x,flush=True)
(out/'external-links.json').write_text(json.dumps({'counts':dict(counts),'urls':rows,'reused_unchanged_external_evidence':reused,'baseline':str(baseline) if baseline else None,'own_content_downloads':0},ensure_ascii=False,indent=2),encoding='utf8')
