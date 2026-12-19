from pathlib import Path
from datetime import datetime
from html.parser import HTMLParser
from xml.etree import ElementTree as ET
import importlib,json,hashlib,subprocess,re,urllib.parse,functools,http.server,threading,argparse
parser=argparse.ArgumentParser();parser.add_argument('--static-only',action='store_true',help='No browser; does not satisfy visual QA');parser.add_argument('--citations-only',action='store_true',help='Cross-platform CI gate for release identity, citation type, and exact PDF roles');parser.add_argument('--browser-channel',choices=('chrome','msedge'),help='Use an already installed browser');args=parser.parse_args()
if not (args.static_only or args.citations_only):from playwright.sync_api import sync_playwright
G=Path(__file__).resolve().parents[1];D=G/'docs';V=Path(__import__('os').environ.get('PORTAL_BUILD_INPUTS',G.parent.parent/'portal-build-vendor'));O=Path(__import__('os').environ['PORTAL_QA_OUT'])/'portal-scholarly-qa' if __import__('os').environ.get('PORTAL_QA_OUT') else G.parent.parent/'portal-scholarly-qa';O.mkdir(exist_ok=True)
sch=importlib.import_module('portal-scholarly')
importlib.import_module('portal-chronology-qa').verify_cases()
importlib.import_module('portal-reader-frontmatter-qa').verify_cases()
m=json.loads((G/'portal-build-manifest.json').read_text(encoding='utf8'));index=json.loads((D/'research-index.json').read_text(encoding='utf8'))
base=index['site'];short=json.loads((G/'tools/portal-english-works.json').read_bytes());slugs=('myerson','domination','identifying-codes',*short);langs=('en','ru','es','ja','zh-Hans','zh-Hant');counts={'myerson':9,'domination':9,'identifying-codes':5,**{s:c['reference_count'] for s,c in short.items()}}
canonical=__import__('importlib').import_module('portal-source');_,works,_,_,_=canonical.load(canonical.Disk(G))
counts['identifying-codes']=works['identifying-codes']['config'].get('reference_count',5)
expected_langs=lambda s:tuple(short[s]['languages']) if s in short else langs
def sha(b):return hashlib.sha256(b).hexdigest()
def route(l,s=''):return (l+'/' if l!='en' else '')+(s+'/' if s else '')+'index.html'
class P(HTMLParser):
 def __init__(self):super().__init__();self.meta={};self.ld=[];self.active=False;self.links=[];self.in_bib=False;self.bib=[]
 def handle_starttag(self,t,a):
  a=dict(a)
  if t=='meta' and a.get('name'):self.meta[a['name']]=a.get('content')
  if t=='script' and a.get('type')=='application/ld+json':self.active=True
  if t=='link':self.links.append(a)
  if t=='code' and a.get('id')=='bibtex':self.in_bib=True
 def handle_data(self,d):
  if self.active:self.ld.append(json.loads(d))
  if self.in_bib:self.bib.append(d)
 def handle_endtag(self,t):
  if t=='script':self.active=False
  if t=='code':self.in_bib=False
assert {r['id'] for r in index['works']}==set(slugs) and len(index['works'])==len(slugs)
# Cross-surface release identity: the existing registration evidence must
# agree with both catalogues and with current public version assets.
import copy
from urllib.parse import urlsplit
root_index=json.loads((G/'research-index.json').read_text(encoding='utf8'))
registered=json.loads((G/'tools/portal-doi-registration.json').read_text(encoding='utf8'))['works']
assert root_index['schema']=='research-portfolio/2'
negative=0; historical_verified=0
# Tests deliberately use the native manifest type, not the renderer under test.
def bib_fields(text):
 return dict(re.findall(r'(?m)^  ([a-z]+) = \{([^\n]*)\},?$',text))
def pdf_signature(a):
 return a['bytes'],a['sha256']
native_status={'publication-preprint':'preprint','publication':'publication'}

for r in index['works']:
 slug=r['id'];work=r['work'];repo=r['repository'].rsplit('/',1)[1]
 row=next(x for x in root_index['projects'] if x['id']==repo)
 revision=row['current_publication']
 assert row['release']==revision['release_tag'] and row['doi']==revision['doi'] and revision['release_url']==r['release']
 assert revision['landing_status']=='local_candidate_not_deployed'
 assert 'historical_catalogue_record' in row
 rec=works[slug]; source_d=rec['registration']
 assert registered.get(slug)==source_d
 expected_status=native_status[(source_d or {}).get('resource_type','publication-preprint')]
 bib=(D/slug/'citation.bib').read_text(encoding='utf8'); fields=bib_fields(bib)
 assert fields['howpublished']==expected_status.capitalize() and r['status']==expected_status,(slug,'wrong current native publication type')
 assert fields['note'].split(';')[0]=='Version '+revision['version']== 'Version '+r['version']
 assert fields['url']==(source_d['doi_url'] if source_d else revision['release_url'])
 assert fields.get('doi')==(source_d['doi'] if source_d else None)
 current_pdf={a['url'].rsplit('/',1)[1]:a for a in r['pdfs']}
 discovery_pdf={a['url'].rsplit('/',1)[1]:a for a in r['discovery']['assets'] if a['media_type']=='application/pdf'}
 catalogue_pdf={a['name']:(a['size'],a['sha256']) for a in revision['assets'] if a['name'].endswith('.pdf')}
 assert set(current_pdf)==set(discovery_pdf)==set(catalogue_pdf),(slug,'current release PDF sets differ')
 graph=json.loads((D/slug/'metadata.jsonld').read_text(encoding='utf8'))
 graph_pdf={a['contentUrl'].rsplit('/',1)[1]:a for a in graph['associatedMedia'] if a['encodingFormat']=='application/pdf'}
 assert set(graph_pdf)==set(current_pdf),(slug,'JSON-LD PDF inventory differs')
 for name,a in current_pdf.items():
  expected_role='supplement' if re.match(r'^(?:Proof-|Technical-)?Supplement(?:[.-]|$)',name) else 'article'
  assert a['role']==discovery_pdf[name]['role']==graph_pdf[name]['name']==expected_role,(slug,name,'wrong PDF role')
  assert pdf_signature(a)==pdf_signature(discovery_pdf[name])==catalogue_pdf[name],(slug,name,'wrong current PDF edition')
 assert current_pdf[work['encoding']['contentUrl'].rsplit('/',1)[1]]['role']=='article'
 for lang in expected_langs(slug):
  parsed=P();parsed.feed((D/route(lang,slug)).read_text(encoding='utf8'))
  assert ''.join(parsed.bib)==bib,(slug,lang,'display/download citation mismatch')
  if lang=='en':
   assert parsed.ld==[{'@context':'https://schema.org',**work}],(slug,'landing JSON-LD differs from catalogue')
   assert parsed.meta.get('citation_doi')==fields.get('doi'),(slug,'landing Highwire DOI differs from BibTeX')
   assert parsed.meta.get('citation_pdf_url')==work['encoding']['contentUrl'],(slug,'landing Highwire PDF differs from catalogue')
 if source_d:
  assert graph['identifier']['value']==work['identifier']['value']==fields['doi']
  assert graph['sameAs']==[source_d['doi_url'],revision['release_url']]
 else:
  assert 'identifier' not in graph and 'identifier' not in work
 for historical in rec['history']:
  h=historical.get('registration')
  if not h or h.get('state')!='findable':continue
  assert historical['published_at']<=revision['release_published_at'],(slug,'confirmed newer edition not selected',historical['tag'])
  if h['doi']==fields.get('doi'):
   assert historical['tag']==revision['release_tag'],(slug,'historical DOI promoted into current citation')
   continue
  if slug=='myerson' and historical['tag']=='v4.0.1':
   assert h['doi']=='10.5281/zenodo.25166345'
   old=next(a for a in h['assets'] if a['name']=='Article.en.pdf')
   assert sha((D/slug/'history'/historical['tag']/old['name']).read_bytes())==old['sha256']
   assert h['doi_url'] not in graph.get('sameAs',()) and h['doi']!=fields.get('doi')
   historical_verified+=1
 if slug not in registered:
  assert r['doi'] is None and row['doi'] is None
  if slug in short and short[slug].get('reserved_doi'):
   reserved=short[slug]['reserved_doi']
   assert 'doi = {'+reserved+'}' not in (D/slug/'citation.bib').read_text(encoding='utf8')
   for name in ('index.html','article.md','metadata.jsonld','linkset.json','statements.json'):
    assert reserved not in (D/slug/name).read_text(encoding='utf8'),name
   for state in ('reserved','findable'):
    fake={'doi':reserved,'version':r['version'],'release_url':r['release'],'state':state}
    try:sch.bind_registration({'doi':reserved,'version':r['version'],'release':r['release']},fake,revision)
    except ValueError:pass
    else:raise AssertionError('Unconfirmed DOI registration accepted')
  continue
 d=registered[slug];c={'doi':r['doi']['value'],'version':r['version'],'release':r['release']}
 assert sch.bind_registration(c,d,revision)==d
 assert row['release']==revision['release_tag'] and row['doi']==d['doi']
 assert d['title']==work['name'] and revision['publication_status']=='github_and_zenodo_public'
 for key,value in [('doi','10.5281/zenodo.0'),('state','draft'),('version','wrong'),('release_url','https://github.com/wrong/release'),('concept_doi',d['doi']),('doi_url','https://example.com/')]:
  wrong=copy.deepcopy(d);wrong[key]=value
  try:sch.bind_registration(c,wrong,revision)
  except ValueError:negative+=1
  else:raise AssertionError(('accepted wrong registration',slug,key))
 wrong=copy.deepcopy(d);wrong['assets'][0]['sha256']='0'*64
 try:sch.bind_registration(c,wrong,revision)
 except ValueError:negative+=1
 else:raise AssertionError('accepted changed file digest')
 wrong=copy.deepcopy(d);wrong['assets'].append(copy.deepcopy(wrong['assets'][0]))
 try:sch.bind_registration(c,wrong,revision)
 except ValueError:negative+=1
 else:raise AssertionError('accepted duplicate asset')
 bib=(D/slug/'citation.bib').read_text(encoding='utf8')
 assert 'doi = {'+d['doi']+'}' in bib and 'url = {'+d['doi_url']+'}' in bib
 for l in expected_langs(slug):
  raw=(D/route(l,slug)).read_text(encoding='utf8')
  assert 'href="'+d['doi_url']+'"' in raw and 'href="https://doi.org/'+d['concept_doi']+'"' in raw
 assert d['doi_url'] in (G/'README.md').read_text(encoding='utf8')
assert negative==8*len(registered) and historical_verified==1
ns={'a':'http://www.w3.org/2005/Atom'}
feed=ET.parse(D/'atom.xml').getroot()
categories={e.find('a:id',ns).text:e.find('a:category',ns).get('term') for e in feed.findall('a:entry',ns)}
assert categories=={r['work']['@id']:r['status'] for r in index['works']}
if args.citations_only:
 print(json.dumps({'status':'PASS_CITATION_RELEASE_IDENTITY','works':len(index['works']),'localized_citations':sum(len(expected_langs(r['id'])) for r in index['works']),'exact_current_pdf_roles':sum(len(r['pdfs']) for r in index['works']),'registration_negative_controls':negative,'historical_fixtures':historical_verified}),flush=True)
 raise SystemExit(0)
ids=set();pdf_count=abstract_count=ref_count=0
for r in index['works']:
 slug=r['id'];work=r['work'];w={'myerson':'M10','domination':'M11','identifying-codes':'M7',**{s:c['w'] for s,c in short.items()}}[slug]
 assert work['@id']==base+slug+'/#work' and work['@id'] not in ids
 ids.add(work['@id'])
 assert work['@type']=='ScholarlyArticle' and work['author']['name']=='Timur Bakhodirkhodzhaev'
 assert work['author']['@id']=='https://orcid.org/0009-0009-0068-8582'
 assert work['inLanguage']=='en' and work['abstract']==r['abstracts']['en']
 assert r['status']==sch.publication_kind({'registration':registered.get(slug)})
 if r['doi']:assert r['doi']['status']=='registered_findable' and work['identifier']['value']==r['doi']['value'] and r['doi']['url'] in work['sameAs']
 else:assert 'identifier' not in work
 assert len(r['references'])==counts[slug];ref_count+=len(r['references'])
 assert len(r['abstracts'])==(1 if w=='M7' or slug in short else 2) and set(r['reader_pages'])==set(expected_langs(slug))
 for l,a in r['abstracts'].items():
  source=r['abstract_sources'][l];k=w+'/'+source['commit']+'/'+source['path'];f=m['sources'][k]
  raw=(V/'blobs'/f['git_blob']).read_bytes()
  assert sha(raw)==f['sha256']
  assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==f['git_blob']
  src=raw.decode('utf-8-sig');assert sch.abstract_md(src,w,l)==a
  if l=='en':assert sch.reference_entries(src,works[slug]['config'],counts[slug])==r['references']
  if w!='M7' or works[slug]['config'].get('reader_format')=='theorem-markdown':
   if slug in short or w=='M7':
    k=re.search(r'\\textbf\{Keywords[.:]\}\s*([^\n\\]+?)\.\s*(?:\\par|\\\\\s*\\textbf\{MSC2020[.:]\})',src);assert k,(slug,l,'missing source keywords')
    words=[x.strip() for x in re.split(r';|,(?=\s)' if r'\begin{abstract}' in src else r';',k[1])]
    assert r['keywords'][l]==words
   else:assert len(r['keywords'][l])==(6 if w=='M10' else 5)
   assert all(0<len(x)<110 and '\\' not in x for x in r['keywords'][l])
  abstract_count+=1
 for a in r['pdfs']:
  raw=(D/a['url'].removeprefix(base)).read_bytes();assert len(raw)==a['bytes'] and sha(raw)==a['sha256'];pdf_count+=1
 for l in expected_langs(slug):
  p=route(l,slug);q=P();q.feed((D/p).read_text(encoding='utf8'))
  assert q.meta['robots']==__import__('importlib').import_module('portal-integrity').robots_policy(m['discovery']['indexing'],True)
  assert len(q.ld)==1
  if l=='en':
   assert q.ld[0]=={'@context':'https://schema.org',**work}
   assert q.meta['citation_title']==work['name'] and q.meta['citation_author']==work['author']['name']
   assert q.meta['citation_pdf_url']==work['encoding']['contentUrl'] and q.meta['citation_language']=='en'
   assert q.meta['citation_publication_date']==((r['doi']['registered_utc'][:10] if r['doi'] else work['datePublished']).replace('-','/'))
   assert urllib.parse.urlsplit(q.meta['citation_pdf_url']).path.rsplit('/',1)[0]+'/'==urllib.parse.urlsplit(work['url']).path
   assert q.meta.get('citation_doi')==(r['doi']['value'] if r['doi'] else None)
  else:
   assert not any(k.startswith('citation_') for k in q.meta)
   assert q.ld[0]['@type']=='WebPage' and q.ld[0]['inLanguage']==l and q.ld[0]['about']['@id']==work['@id']
  assert {x.get('hreflang') for x in q.links if x.get('hreflang')}==set(expected_langs(slug))|{'x-default'}
  assert not any(x.get('type') in ('application/atom+xml','application/rss+xml') for x in q.links)
  assert any(x.get('rel')=='describedby' and x.get('type')=='application/json' for x in q.links)
assert (pdf_count,abstract_count,ref_count)==(7+sum(len(c['pdfs']) for c in short.values()),5+len(short),18+counts['identifying-codes']+sum(c['reference_count'] for c in short.values()))
ns={'a':'http://www.w3.org/2005/Atom'};feed=ET.parse(D/'atom.xml').getroot();entries=feed.findall('a:entry',ns)
assert len(entries)==len(slugs) and {e.find('a:id',ns).text for e in entries}==ids
for e in entries:
 r=next(r for r in index['works'] if r['work']['@id']==e.find('a:id',ns).text)
 assert e.find('a:category',ns).get('term')==r['status']
 assert e.find('a:published',ns).text==r['first_work_published_at']
 registration=registered.get(r['id']) or {}
 archive=registration.get('archive_published_at')
 def timestamp(value):return datetime.fromisoformat(value.replace('Z','+00:00'))
 if archive is not None:
  assert r['first_work_published_at']==archive and archive[:10]==r['work']['datePublished']
  assert timestamp(archive)<=timestamp(r['first_release_published_at'])<=timestamp(r['release_published_at'])
 else:
  assert r['first_release_published_at']<=r['first_work_published_at']<=r['release_published_at']
 assert e.find('a:updated',ns).text==max(r['release_published_at'],(r['doi'] or {}).get('registered_utc','')) and e.find('a:summary',ns).text==r['abstracts']['en']
assert all(r['work']['url'] in (D/'llms.txt').read_text(encoding='utf8') for r in index['works'])
vf=D/'googlea538e0d1e59d3bf4.html'
assert vf.read_bytes()==Path(r'C:\Yandex\googlea538e0d1e59d3bf4.html').read_bytes()
if args.static_only:
 receipt={'status':'PASS_STATIC_LOCAL','work_ids':sorted(ids),'source_abstracts':abstract_count,'source_references':ref_count,'exact_current_pdfs':pdf_count,'scholar_primary_pages':len(slugs),'localized_reader_pages':sum(len(expected_langs(s))-1 for s in slugs),'feed_entries':len(entries),'browser_qa':'NOT_RUN','verification_file_preserved':True,'registration_negative_controls':negative}
 (O/'static-metadata-receipt.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n',encoding='utf8');print(json.dumps(receipt,ensure_ascii=False),flush=True);raise SystemExit(0)
# Test the new scholarly presentation, not merely metadata syntax.
class H(http.server.SimpleHTTPRequestHandler):
 def log_message(self,*a):pass
server=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(H,directory=str(D)))
threading.Thread(target=server.serve_forever,daemon=True).start();url=f'http://127.0.0.1:{server.server_port}/'
checks=[]
try:
 with sync_playwright() as pw:
  b=pw.chromium.launch(headless=True,**({'channel':args.browser_channel} if args.browser_channel else {}))
  for width in (390,1440):
   ctx=b.new_context(viewport={'width':width,'height':1000});ctx.route('**/*',lambda route:route.continue_() if route.request.url.startswith(url) else route.abort())
   p=ctx.new_page()
   for l in langs:
    for s in slugs:
     if l not in expected_langs(s):continue
     r=next(r for r in index['works'] if r['id']==s)
     p.goto(url+route(l,s),wait_until='load')
     if l in r['abstracts']:
      assert p.locator('.manuscript-abstract').is_visible()
      assert len(p.locator('.manuscript-abstract').inner_text())>350
      if p.locator('.reader-guide').count():
       assert not p.locator('.reader-guide').get_attribute('open')
       p.locator('.reader-guide summary').click()
       assert p.locator('.reader-guide').get_attribute('open') is not None
     else:assert p.locator('.manuscript-abstract').count()==0
     p.locator('.article-nav a[href="#citation"]').click()
     p.locator('.scholarly-references').wait_for(state='visible',timeout=5000)
     assert p.locator('.scholarly-references li').count()==counts[s]
     assert not p.evaluate('document.documentElement.scrollWidth>innerWidth')
     checks.append({'lang':l,'slug':s,'width':width})
     if l=='en' and s=='myerson':
      p.screenshot(path=str(O/f'references-{width}.png'))
      p.locator('.article-nav a[href="#abstract"]').click();p.screenshot(path=str(O/f'abstract-{width}.png'))
   ctx.close()
  b.close()
finally:server.shutdown();server.server_close()
receipt={'status':'PASS_LOCAL','work_ids':sorted(ids),'source_abstracts':abstract_count,'source_references':ref_count,'exact_current_pdfs':pdf_count,'scholar_primary_pages':len(slugs),'localized_reader_pages':sum(len(expected_langs(s))-1 for s in slugs),'feed_entries':len(entries),'checks':checks,'verification_file_preserved':True,'registration_negative_controls':negative}
(O/'metadata-receipt.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2),encoding='utf8')
print('PASS',len(checks),'browser scholarly checks;',len(slugs),'work IDs;',abstract_count,'pinned abstracts;',ref_count,'source references;',pdf_count,'exact current PDFs',flush=True)
