"""Anonymous machine consumer regression; exact source and public-scope checks."""
from pathlib import Path
from html.parser import HTMLParser
from xml.etree import ElementTree as ET
from urllib.parse import urlsplit,unquote,urljoin
import hashlib,json,subprocess,re,http.server,functools,threading,urllib.request,collections,copy
G=Path(__file__).resolve().parents[1];D=G/'docs';V=Path(__import__('os').environ.get('PORTAL_BUILD_INPUTS',G.parent.parent/'portal-build-vendor'));O=Path(__import__('os').environ['PORTAL_QA_OUT'])/'portal-discovery-qa' if __import__('os').environ.get('PORTAL_QA_OUT') else G.parent.parent/'portal-discovery-qa';O.mkdir(exist_ok=True)
BASELINE='2474241e1d79cad9262b611d9f7925c694060e0f'
def read(p):return json.loads(p.read_text(encoding='utf8'))
def sha(b):return hashlib.sha256(b).hexdigest()
M=read(G/'portal-build-manifest.json');I=read(D/'research-index.json');BASE=I['site'];L=read(G/'tools/portal-locales.json');LANGS=list(L)
short=read(G/'tools/portal-english-works.json');WORKS={'myerson':('M10',12),'domination':('M11',11),'identifying-codes':('M7',4),**{s:(c['w'],c['statement_count']) for s,c in short.items()}}
def local(u):
 assert u.startswith(BASE),u
 path=unquote(urlsplit(u).path[len(urlsplit(BASE).path):])
 p=(D/path).resolve()
 assert p.is_relative_to(D.resolve()),u
 return p/'index.html' if p.is_dir() else p
def source(w,ref,name):
 x=M['sources']['/'.join((w,ref,name))];b=(V/'blobs'/x['git_blob']).read_bytes()
 assert sha(b)==x['sha256']
 assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==x['git_blob']
 return b,x
class H(HTMLParser):
 def __init__(self):super().__init__();self.links=[];self.ids=set();self.meta={};self.ld=[];self.on=False;self.scripts=[]
 def handle_starttag(self,t,a):
  a=dict(a)
  if t=='link':self.links.append(a)
  if 'id' in a:self.ids.add(a['id'])
  if t=='meta' and a.get('name'):self.meta[a['name']]=a.get('content')
  if t=='script':
   if a.get('src'):self.scripts.append(a['src'])
   if a.get('type')=='application/ld+json':self.on=True
 def handle_data(self,d):
  if self.on:self.ld.append(json.loads(d))
 def handle_endtag(self,t):
  if t=='script':self.on=False
def parse(b):h=H();h.feed(b.decode('utf8'));return h
def remove_targets(s):return re.sub(r'\]\(([^)\s]+)\)','](LINK)',s)
counts=collections.Counter();paths=set();mime={};local_link_count=0
def check_local_links(s):
 global local_link_count
 for u in re.findall(r'\]\(([^)\s]+)\)',s):
  assert urlsplit(u).scheme in ('https','http'),u
  if not u.startswith(BASE):continue
  p=local(u);assert p.is_file(),u
  f=urlsplit(u).fragment
  if f and p.suffix=='.html':assert f in parse(p.read_bytes()).ids,u
  if f.startswith('page=') and p.suffix=='.pdf':assert 1<=int(f[5:])<=M['pdf_pages'][p.relative_to(D).as_posix()],u
  local_link_count+=1
def check_identity(r,meta):
 w=r['work'];d=r['discovery']
 assert meta['@context']=='https://schema.org' and meta['@id']==w['@id']==d['work_id']
 assert all(meta[k]==v for k,v in w.items()),r['id']
 assert w['@type']=='ScholarlyArticle'
 if r['doi']:assert r['doi']['status']=='registered_findable' and meta['identifier']['value']==r['doi']['value']
 else:assert 'identifier' not in meta
 assert len(meta['associatedMedia'])==len(d['assets'])
 assert {x['contentUrl'] for x in meta['associatedMedia']}=={x['url'] for x in d['assets']}
 assert meta['license']=='https://creativecommons.org/licenses/by/4.0/' and meta['usageInfo']==w['url']+'#rights'
assert {r['id'] for r in I['works']}==set(WORKS) and len(I['works'])==len(WORKS)
all_ids=set()
for r in I['works']:
 slug=r['id'];w,n=WORKS[slug];d=r['discovery'];work=r['work'];landing=work['url'];work_langs=short[slug]['languages'] if slug in short else LANGS
 assert set(r['reader_pages'])==set(work_langs)
 meta=read(local(d['metadata_url']));check_identity(r,meta)
 assert d['statement_count']==n
 assert d['version_id'].startswith(landing+'#version-')
 ls=read(local(d['linkset_url']))['linkset'];anchors={x['anchor']:x for x in ls};assert len(anchors)==len(ls)
 primary=anchors[landing]
 assert 'cite-as' not in primary
 assert {x['href'] for x in primary['item']}=={a['url'] for a in d['assets']}
 assert {x['href'] for x in primary['describedby']}=={d['metadata_url'],d['statements_url'],landing+'citation.bib'}
 for x in primary['item']+primary['alternate']:
  assert isinstance(x['hreflang'],list) and len(x['hreflang'])==1 and x['hreflang'][0] in LANGS
 assert {x['hreflang'][0] for x in primary['alternate']}==set(work_langs)
 assert primary['author']==[{'href':work['author']['@id']}]
 assert primary['license']==[{'href':meta['license']}]
 assert len(primary['alternate'])==len(work_langs)
 for a in d['assets']:
  b=local(a['url']).read_bytes();assert sha(b)==a['sha256'] and len(b)==a['bytes'],a['url']
  assert anchors[a['url']]['collection']==[{'href':landing,'type':'text/html'}]
  if a['role'].endswith('_source'):
   original,_=source(w,a['source_commit'],a['source_path']);assert original==b
   counts['exact_tex']+=1
  else:counts['exact_current_pdf']+=1
  paths.add(a['url'])
 for u in (d['metadata_url'],d['statements_url'],landing+'citation.bib'):
  assert anchors[u]['describes']==[{'href':landing,'type':'text/html'}]
  paths.add(u)
 paths.add(d['linkset_url'])
 st=read(local(d['statements_url']));assert st['work_id']==work['@id'] and st['version_id']==d['version_id']
 assert st['release_tag']==r['release'].rsplit('/',1)[1]
 assert re.fullmatch(r'[a-f0-9]{40}',st['source_commit'])
 assert d['version_id']==landing+'#version-'+st['release_tag']+'-'+st['source_commit']
 assert all(x['source_commit']==st['source_commit'] for x in st['statements'])
 assert len(st['statements'])==len(work_langs)*n
 ids={a['id'] for a in st['statements']};assert len(ids)==n and not all_ids&ids
 all_ids|=ids
 for lang in work_langs:
  rd=next(a for a in d['readers'] if a['language']==lang);md=local(rd['url']).read_bytes()
  assert sha(md)==rd['sha256'] and len(md)==rd['bytes']
  txt=md.decode('utf8');assert 'not a separate publication or the complete proof manuscript' in txt
  original_abstract=r['abstracts'].get(lang)
  display_abstract=__import__('importlib').import_module('portal-discovery').reader_editorial_text(original_abstract)
  assert rd['scope']==(('editorial_summary_of_original_abstract' if display_abstract!=original_abstract else 'original_manuscript_abstract') if original_abstract else 'localized_overview')
  if original_abstract:
   assert txt.count(display_abstract)==1
   if display_abstract!=original_abstract:assert original_abstract not in txt
  assert anchors[rd['url']]['collection']==[{'href':landing,'type':'text/html'}]
  check_local_links(txt)
  orig,src=source(w,rd['source_commit'],rd['source_path']);original=orig.decode('utf-8-sig').replace('\r\n','\n')
  assert rd['source_sha256']==src['sha256']
  rows=[x for x in st['statements'] if x['language']==lang];assert [a['number'] for a in rows]==list(range(1,n+1))
  h=parse(local(rd['reader_url']).read_bytes());assert h.meta['robots']==__import__('importlib').import_module('portal-integrity').robots_policy(M['discovery']['indexing'],True)
  assert {'result-'+str(i) for i in range(1,n+1)}<=h.ids
  assert len([a for a in h.links if a.get('rel')=='alternate' and a.get('type')=='text/markdown'])==1
  assert all(urljoin(rd['reader_url'],next(a['href'] for a in h.links if a.get('rel')==rel and a.get('type')==typ))==u for rel,typ,u in [('alternate','text/markdown',rd['url']),('describedby','application/ld+json',d['metadata_url']),('linkset','application/linkset+json',d['linkset_url'])])
  if lang=='en':
   assert h.ld==[{'@context':'https://schema.org',**work}]
   assert h.meta['citation_pdf_url']==work['encoding']['contentUrl'] and h.meta.get('citation_doi')==(r['doi']['value'] if r['doi'] else None)
   assert {urljoin(landing,a['href']) for a in h.links if a.get('rel')=='item'}=={a['url'] for a in d['assets']}
  else:assert h.ld[0]['@type']=='WebPage' and h.ld[0]['about']['@id']==work['@id'] and not any(k.startswith('citation_') for k in h.meta)
  if rows[0]['kind']=='statement':
   cfg=read(G/'publications'/f'{slug}.json')['config']
   if cfg.get('tex_reader'):
    def pdf(name):return source(w,rd['source_commit'],name)[0]
    original=__import__('importlib').import_module('portal-tex-reader').project(original,pdf(cfg['tex_reader']['pdf']),cfg,pdf)
   if slug in short or slug=='identifying-codes':
    section=re.search(r'(?ms)^## '+re.escape(cfg.get('reader_section','Main results'))+r'\s*\n(.*?)(?=^## |\Z)',original);assert section,(slug,lang);original=section[1]
   # Independent source extraction for either supported heading convention.
   headings=list(re.finditer(r'^### (\d+)\.\s+(.+)$',original,re.M))
   named=not headings
   if named:headings=list(re.finditer(r'^### ((?:Theorem|Corollary|Lemma|Proposition) (\d+) — .+)$',original,re.M))
   assert len(headings)==n
   for i,(a,m) in enumerate(zip(rows,headings)):
    b=original[m.end():headings[i+1].start() if i+1<n else len(original)].strip()
    assert a['source_markdown']==b and a['title']==(m[1] if named else m[2]),(slug,lang,i)
    assert remove_targets(a['markdown'])==remove_targets(b) and a['markdown'] in txt
    check_local_links(a['markdown'])
    counts['exact_statement_expressions']+=1
  else:
   for a in rows:
    assert a['source_markdown'] in original
    assert a['source_markdown'].endswith('| '+a['lower_bound']+' | '+a['upper_bound']+' |')
    assert a['localized_markdown']==a['markdown'] and a['markdown'] in txt
    assert a['title']==L[lang]['grids'][a['number']-1] and a['exact']==(a['lower_bound']==a['upper_bound'])
    counts['exact_bound_expressions']+=1
  for a in rows:
   assert a['reader_url']==rd['reader_url']+'#result-'+str(a['number']) and a['source_sha256']==src['sha256']
  paths.add(rd['reader_url']);paths.add(rd['url']);counts['readers']+=1
 counts['work_records']+=1
m7_theorem=any(r['kind']=='statement' for r in read(D/'identifying-codes/statements.json')['statements'])
assert dict(counts)=={'exact_tex':7+sum(1+bool(c.get('supplement_source')) for c in short.values()),'exact_current_pdf':7+sum(len(c['pdfs']) for c in short.values()),'exact_statement_expressions':138+(24 if m7_theorem else 0)+sum(c['statement_count']*len(c['languages']) for c in short.values()),'readers':18+sum(len(c['languages']) for c in short.values()),'work_records':len(WORKS),**({} if m7_theorem else {'exact_bound_expressions':24})},counts
assert len(all_ids)==sum(n for w,n in WORKS.values())
for f in ('llms.txt','llms-full.txt'):
 txt=(D/f).read_text(encoding='utf8');check_local_links(txt)
 for r in I['works']:assert r['discovery']['readers'][0]['url'] in txt or (f=='llms-full.txt' and (local(r['discovery']['readers'][0]['url']).read_text(encoding='utf8').rstrip() in txt))
# Preserve all previously delivered scientific and verification bytes.
baseline=subprocess.check_output(['git','-C',str(G),'ls-tree','-r','--name-only',BASELINE,'--','docs']).decode().splitlines()
protected=[p for p in baseline if p.endswith(('.pdf','.bib')) or '/evidence/raw/' in p or re.fullmatch(r'docs/google[0-9a-f]+\.html',p)]
# Keep historical bytes even when a current filename advances to a later release.
# Exact current PDFs and their source-bound digests were verified above.
history=read(G/'tools/portal-release-history.json')
updated_bib=set();moved_pdfs={}
for p in protected:
 original=subprocess.check_output(['git','-C',str(G),'show',BASELINE+':'+p])
 current=(G/p).read_bytes()
 if current==original:continue
 slug=p.split('/')[1]
 if p==f'docs/{slug}/citation.bib':
  r=next(x for x in I['works'] if x['id']==slug)
  rec=read(G/'publications'/f'{slug}.json')
  cfg=rec['config'];edition=rec['catalogue']['current_publication']
  bib=current.decode('utf8')
  # Generated current citation follows actual source; immutable older release bytes remain protected.
  def fields(text):
   return dict(re.findall(r'(?m)^  ([a-z]+) = \{([^\n]*)\},?$',text))
  before=fields(original.decode('utf8'));after=fields(bib)
  assert set(after)==({'author','title','year','howpublished','note','url'}|({'doi'} if r['doi'] else set())),p
  assert all(after[k]==before[k] for k in ('author','year')),p
  # Generated current types may advance only when confirmed native metadata does.
  native=(rec.get('registration') or {}).get('resource_type','publication-preprint')
  assert after['howpublished']=={'publication':'Publication','publication-preprint':'Preprint'}[native],p
  if after['title']!=before['title']:
   # A successor title must match the verified registered edition.
   assert cfg.get('reader_format')=='theorem-markdown' and rec.get('registration') and after['title']==rec['registration']['title'],p
   assert cfg['version']!=before['note'].split(';')[0].removeprefix('Version '),p
  assert after['note']=='Version '+cfg['version']+'; manuscript dated '+cfg['first']+('; revised '+cfg['rev'] if cfg['rev']!=cfg['first'] else ''),p
  assert after['url']==(r['doi']['url'] if r['doi'] else edition['release_url']),p
  if r['doi']:assert after['doi']==r['doi']['value']==edition['doi'],p
  else:assert edition['doi'] is None,p
  updated_bib.add(p)
 elif p.endswith('.pdf') and len(p.split('/'))==3:
  digest='sha256:'+sha(original)
  candidates=[D/slug/'history'/v['tag']/a['name'] for v in history[slug][1:] for a in v['assets'] if a['digest']==digest and a['name']==Path(p).name]
  assert candidates and all(q.is_file() and q.read_bytes()==original for q in candidates),(p,'historical PDF not preserved')
  r=next(x for x in I['works'] if x['id']==slug)
  expected=[a for a in r['pdfs'] if local(a['url'])==G/p]
  assert len(expected)==1 and expected[0]['sha256']==sha(current),(p,'unbound current PDF')
  moved_pdfs[p]=[q.relative_to(G).as_posix() for q in candidates]
 else:raise AssertionError((p,'protected original changed'))
ns={'s':'http://www.sitemaps.org/schemas/sitemap/0.9'};sm=ET.parse(D/'sitemap.xml').getroot()
topic_urls={t['url'] for t in json.loads((D/'topics.json').read_bytes())['topics']}
expected_primary=len(LANGS)+sum(len(short[s]['languages']) if s in short else len(LANGS) for s in WORKS)+len(topic_urls)
assert len(sm)==expected_primary and len({x.find('s:loc',ns).text for x in sm})==expected_primary
source_contract=__import__('importlib').import_module('portal-source')
cat,canonical,_,_,_=source_contract.load(source_contract.Disk(G))
expected_lastmod=max([cat['catalogue']['updated'],*(w['config']['rev'] for w in canonical.values())])
assert re.fullmatch(r'\d{4}-\d{2}-\d{2}',expected_lastmod)
for x in sm:
 u=x.find('s:loc',ns).text;assert local(u).is_file() and x.find('s:lastmod',ns).text==expected_lastmod
 paths.add(u)
# Anonymous HTTP crawler uses the same published URL paths locally, without executing JS.
class Handler(http.server.SimpleHTTPRequestHandler):
 def log_message(self,*a):pass
server=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(Handler,directory=str(D)))
threading.Thread(target=server.serve_forever,daemon=True).start();mirror=f'http://127.0.0.1:{server.server_port}/'
def fetch(u):
 with urllib.request.urlopen(mirror+u.removeprefix(BASE),timeout=10) as res:
  raw=res.read();assert res.status==200 and raw==local(u).read_bytes(),u
  mime[u]=res.headers.get_content_type()
  return raw
try:
 home=parse(fetch(BASE))
 index_url=urljoin(BASE,next(a['href'] for a in home.links if a.get('rel')=='describedby' and a.get('type')=='application/json'))
 assert json.loads(fetch(index_url))==I
 for r in I['works']:
  h=parse(fetch(r['work']['url']))
  u=urljoin(r['work']['url'],next(a['href'] for a in h.links if a.get('rel')=='describedby' and a.get('type')=='application/ld+json'))
  check_identity(r,json.loads(fetch(u)))
 for u in sorted(paths|{BASE+'llms.txt',BASE+'llms-full.txt',BASE+'atom.xml',BASE+'sitemap.xml'}):fetch(u)
finally:server.shutdown();server.server_close()
# Fail-closed controls, not just successful generated output.
r=next(w for w in I['works'] if w['doi']);meta=read(local(r['discovery']['metadata_url']))
for field,value in (('@id','https://invalid.example/work'),('identifier',r['doi']['value'])):
 bad=copy.deepcopy(meta);bad[field]=value
 try:check_identity(r,bad)
 except AssertionError:pass
 else:raise AssertionError('mutant accepted: '+field)
receipt={'status':'PASS_LOCAL','counts':dict(counts),'version_scoped_result_ids':len(all_ids),'protected_original_files':len(protected)-len(updated_bib),'updated_generated_citations':len(updated_bib),'historical_pdfs_preserved_at_version_paths':moved_pdfs,'local_markdown_links':local_link_count,'anonymous_http_resources':len(mime),'local_mime_types':dict(collections.Counter(mime.values())),'sitemap_urls':len(sm),'negative_controls':2,'publication':'local_only','fair_profile':'partial; registered archive DOIs resolve to Zenodo, not this landing; uncontrolled public response headers'}
(O/'receipt.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
print(json.dumps(receipt,ensure_ascii=False),flush=True)
