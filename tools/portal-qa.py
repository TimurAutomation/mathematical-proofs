from pathlib import Path
import argparse, concurrent.futures, functools, hashlib, http.server, json, re, threading, urllib.parse
from html.parser import HTMLParser
G=Path(__file__).resolve().parents[1];D=G/'docs'
parser=argparse.ArgumentParser();parser.add_argument('--out',type=Path,required=True);parser.add_argument('--static-only',action='store_true',help='No browser; does not satisfy visual QA');parser.add_argument('--browser-channel',choices=('chrome','msedge'),help='Use an already installed browser without downloading a new runtime');args=parser.parse_args()
out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
m=json.loads((G/'portal-build-manifest.json').read_text(encoding='utf8'));H=json.loads((G/'tools/portal-release-history.json').read_text(encoding='utf8'))
class Page(HTMLParser):
 def __init__(self):super().__init__();self.ids=set();self.links=set();self.katex=0;self.h1=0;self.robots=None;self.lang=None;self.alts=set();self.duplicates=[]
 def handle_starttag(self,t,a):
  a=dict(a)
  if 'id' in a:
   if a['id'] in self.ids:self.duplicates.append(a['id'])
   self.ids.add(a['id'])
  if t in ('a','link','script'):
   u=a.get('href',a.get('src'))
   if u:self.links.add(u)
  if 'katex' in a.get('class','').split():self.katex+=1
  if t=='h1':self.h1+=1
  if t=='html':self.lang=a.get('lang')
  if t=='meta' and a.get('name')=='robots':self.robots=a.get('content')
  if t=='link' and a.get('rel')=='alternate' and a.get('hreflang'):self.alts.add(a['hreflang'])
class EditorialPage(HTMLParser):
 """Collect visible row text and link captions in the actual rendered article."""
 def __init__(self):
  super().__init__(convert_charrefs=True);self.stack=[];self.rows=[];self.row=None;self.anchor=None
 def handle_starttag(self,t,a):
  a=dict(a);classes=set(a.get('class','').split())
  if t in ('ol','ul'):
   kind='references' if 'scholarly-references' in classes else 'materials' if 'material-list' in classes else 'rights' if 'resource-list' in classes and any(k=='rights-section' for k in self.stack) else None
   self.stack.append(kind)
  if t=='section':self.stack.append('rights-section' if a.get('id')=='rights' else 'section')
  if t=='li' and self.stack and self.stack[-1] in ('references','materials','rights'):
   self.row={'kind':self.stack[-1],'text':'','links':[],'print_only':False}
  if self.row is not None and t=='a':
   self.anchor={'href':a.get('href',''),'label':''};self.row['links'].append(self.anchor)
  if self.row is not None and 'print-reference' in classes:self.row['print_only']=True
 def handle_data(self,d):
  if self.row is not None:self.row['text']+=d
  if self.anchor is not None:self.anchor['label']+=d
 def handle_endtag(self,t):
  if t=='a':self.anchor=None
  if t=='li' and self.row is not None:self.rows.append(self.row);self.row=None
  if t in ('ol','ul','section') and self.stack:self.stack.pop()
def editorial_issues(raw,path):
 q=EditorialPage();q.feed(raw)
 issues=[]
 refs=[r for r in q.rows if r['kind']=='references']
 for r in refs:
  if not (r['links'] or r['print_only']):issues.append((path,'reference has no source or print-only reason',r['text']))
  for link in r['links']:
   if not link['href'] or not link['label'].strip():issues.append((path,'empty reference link'))
  if re.search(r'\bDOI(?:\s*[.;·])+\s*DOI\b',r['text'],re.I):issues.append((path,'duplicate DOI caption',r['text']))
 for r in [r for r in q.rows if r['kind']=='materials']:
  for link in r['links']:
   label=link['label'].strip();parts=[x.strip() for x in label.split('·')]
   if len(parts)!=len(set(parts)):issues.append((path,'duplicate material caption',label))
 if refs and not any(r['links'] for r in q.rows if r['kind']=='rights'):issues.append((path,'missing license/attribution link'))
 return len(refs),issues
def editorial_rows(raw,path):
 count,issues=editorial_issues(raw,path)
 assert not issues,issues
 return count

integrity=__import__('importlib').import_module('portal-integrity')
from xml.etree import ElementTree as ET
base=json.loads((D/'research-index.json').read_bytes())['site']
primary={integrity.site_file(D,base,e.text).relative_to(D).as_posix() for e in ET.parse(D/'sitemap.xml').findall('{http://www.sitemaps.org/schemas/sitemap/0.9}url/{http://www.sitemaps.org/schemas/sitemap/0.9}loc')}
pages={}
for p in m['generated_pages']:
 q=Page();q.feed((D/p).read_text(encoding='utf8'));pages[p]=q
 assert q.h1==1 and q.robots==integrity.robots_policy(m['discovery']['indexing'],p in primary),(p,q.h1,q.robots)
bad=[];n=0
for path,s in pages.items():
 for u in s.links:
  v=urllib.parse.urlsplit(u)
  if v.scheme:continue
  dest=((D/path).parent/urllib.parse.unquote(v.path)).resolve() if v.path else D/path
  if not dest.is_file():bad.append((path,u,'missing'));continue
  if v.fragment and dest.suffix=='.html':
   k=dest.relative_to(D).as_posix();frag=urllib.parse.unquote(v.fragment)
   match=re.fullmatch(r'L(\d+)(?:-L(\d+))?',frag);wanted=[frag] if not match else ['L'+x for x in match.groups() if x]
   if k in pages and any(x not in pages[k].ids for x in wanted):bad.append((path,u,'anchor'))
  n+=1
assert not bad,bad[:10]
assert sum(x.katex for x in pages.values())==m['math_count']
assert not m['formula_render_errors'] and not m['unmapped_source_links']
main=[p for p in pages if p in primary]
assert set(main)==primary
assert all(p in primary or p in m.get('topic_alias_paths',[]) or '/evidence/' in p or re.fullmatch(r'(?:(?:ru|es|ja|zh-Hans|zh-Hant)/)?research/[a-z0-9-]+/index\.html',p) for p in pages)
work_pages={integrity.site_file(D,base,u).relative_to(D).as_posix():set(w['reader_pages']) for w in json.loads((D/'research-index.json').read_bytes())['works'] for u in w['reader_pages'].values()}
work_pages.update({t['path']:{'en'} for t in m['topic_pages']})
for p in main:assert pages[p].alts==(work_pages.get(p,{'en','ru','es','ja','zh-Hans','zh-Hant'})|{'x-default'}),p
# Mandatory reader-facing checks in the existing static gate, including CI.
for p in work_pages:
 if p not in {t['path'] for t in m['topic_pages']}:
  editorial_rows((D/p).read_text(encoding='utf8'),p)
# Both catalogue views must be the full cumulative projection of canonical records.
source=__import__('importlib').import_module('portal-source')
catalogue_qa=__import__('importlib').import_module('portal-catalogue-qa')
_,canonical_works,_,_,_=source.load(source.Disk(G))
public_index=json.loads((D/'research-index.json').read_bytes())
# Check the actual versioned density reader and all visible bound cells.
# This is a source/renderer consistency gate, not a new mathematical verdict.
for slug,work in canonical_works.items():
 c=work['config'];st=json.loads((D/slug/'statements.json').read_bytes())
 rows=[r for r in st['statements'] if r['kind']=='density_bound']
 if not rows:continue
 assert st['source_commit']==c['ref'] and st['release_tag']==c['tag']
 from fractions import Fraction
 from html import unescape
 for lang in {r['language'] for r in rows}:
  page=(D/(('' if lang=='en' else lang+'/')+slug+'/index.html')).read_text(encoding='utf8')
  selected=sorted((r for r in rows if r['language']==lang),key=lambda r:r['number'])
  for r in selected:
   parts=[x.strip() for x in r['source_markdown'].strip('|').split('|')]
   assert parts[1:3]==[r['lower_bound'],r['upper_bound']],(slug,'exact source row drift')
   lo,hi=map(Fraction,parts[1:3]);assert 0<lo<=hi<=1 and r['exact']==(lo==hi)
   match=re.search(r'<tr id="result-'+str(r['number'])+r'"><th>(.*?)</th><td>(.*?)</td><td>(.*?)</td></tr>',page,re.S)
   assert match and [unescape(x) for x in match.groups()]==[r['title'],r['lower_bound'],r['upper_bound']],(slug,lang,'visible density drift')
  for topic in (work.get('topics') or []):
   bynum={r['number']:r for r in selected}
   assert [hashlib.sha256(bynum[i]['source_markdown'].encode()).hexdigest() for i in topic['results']]==topic['statement_hashes']
 en={r['number']:r for r in rows if r['language']=='en'}
 for t in (work.get('topics') or []):
  raw=(D/slug/t['slug']/'index.html').read_text(encoding='utf8')
  sec=raw.split('<section id="result">',1)[1].split('</section>',1)[0]
  pairs=re.findall(r'<tr><td>([^<]+)</td><td>([^<]+)</td></tr>',sec)
  assert pairs==[(en[i]['lower_bound'],en[i]['upper_bound']) for i in t['results']],(slug,t['slug'],'visible topic bounds drift')
 print('VERSION_BOUND_DENSITY_PROJECTIONS',slug,c['tag'],len(en),'exact source rows; all locales and topics',flush=True)
for p in sorted(set(main)-set(work_pages)):
 catalogue_qa.check_home(p,(D/p).read_text(encoding='utf8'),canonical_works,m,public_index)
print('CUMULATIVE_PUBLICATIONS_AND_TOPICS',len(canonical_works),len(m['topic_pages']),'canonical topic pages; all locales',flush=True)
print('CUMULATIVE_NEGATIVE_CONTROLS',catalogue_qa.loss_regression((D/'index.html').read_text(encoding='utf8'),canonical_works,m,public_index),flush=True)
# Repository navigation must resolve to the exact same generated public data.
root_catalogue=json.loads((G/'research-index.json').read_bytes())
repo_integrity=__import__('importlib').import_module('portal-integrity')
assert (D/'repository-index.md').read_text(encoding='utf8')=='# Publications and mathematical results\n\n'+repo_integrity.catalogue_table(root_catalogue,public_index)+'\n\n'+repo_integrity.repository_summaries(public_index)+'\n'
assert (D/'repository-references.md').read_text(encoding='utf8')=='# Current publication citations\n\n'+repo_integrity.reference_table(root_catalogue,public_index)+'\n'
assert (D/'research-overview.svg').read_bytes()==(G/'assets/research-overview.svg').read_bytes()
# Historical aliases do not enter the primary scientific catalogue.
aliases={}
for slug,w in canonical_works.items():
 for old,new in w['config'].get('topic_aliases',{}).items():
  aliases[slug+'/'+old+'/index.html']=slug+'/'+new+'/index.html'
assert sorted(aliases)==m.get('topic_alias_paths',[])
for path,target in aliases.items():
 assert path not in primary and target in primary and pages[path].robots=='noindex,nofollow'
 assert any(((D/path).parent/urllib.parse.unquote(urllib.parse.urlsplit(u).path)).resolve()==(D/target).resolve() for u in pages[path].links if not urllib.parse.urlsplit(u).scheme)
print('REPOSITORY_CATALOGUE_PROJECTIONS PASS',flush=True)

# Publishing guard: print-only TeX and doubled headings must not reach public prose.
editorial_font_command=re.compile(r'\\(?:fontsize|selectfont)\b')
repo_abstract_index=(D/'repository-index.md').read_text(encoding='utf8')
assert not editorial_font_command.search(repo_abstract_index),'raw print command in repository abstracts'
article_editorial=__import__('importlib').import_module('portal-discovery')
for w in public_index['works']:
 slug=w['id']
 assert all(not editorial_font_command.search(a) for a in w['abstracts'].values()),(slug,'raw print command in indexed abstract')
 for lang in w['reader_pages']:
  p=D/(('' if lang=='en' else lang+'/')+slug+'/index.html')
  reader_html=p.read_text(encoding='utf8')
  abstract=reader_html.split('<section id="abstract">',1)[1].split('</section>',1)[0]
  assert not editorial_font_command.search(abstract),(slug,lang,'raw print command in reader')
  assert not re.search(r'<span class="result-number">\d+</span><span class="result-title">(?:Theorem|Corollary|Lemma|Proposition) \d+ —',reader_html),(slug,lang,'duplicate scientific number')
  for label in re.findall(r'<p class="resource-links"><a href="[^"]+\?catalogue=research">([^<]+)</a></p>',reader_html):
   assert label==article_editorial.ARTICLE_RESEARCH_NOTES[lang],(slug,lang,'article link looks like release status')
print('EDITORIAL_READER_PROJECTIONS PASS',flush=True)

# Exercise concurrent local review on the actual native build, never on fake science.
if m['discovery']['indexing']=='release_primary_indexable' and (G/'.git').exists():
 __import__('importlib').import_module('portal-shared-preview-qa').run(G)
else:print('Shared-server integration regression requires a native release build in a Git checkout; run separately',flush=True)
# All localized homepages must show newest first by first public article date.
works=json.loads((D/'research-index.json').read_bytes())['works']
expected_order=[w['id'] for w in sorted(works,key=lambda w:w['work']['datePublished'],reverse=True)]
for p in sorted(set(main)-set(work_pages)):
 actual=re.findall(r'<li data-work="([^"]+)"', (D/p).read_text(encoding='utf8'))
 assert actual==expected_order,(p,'research chronology',actual,expected_order)
print('CATALOGUE CHRONOLOGY',expected_order,flush=True)
print('STATIC',len(pages),'pages',n,'internal links',m['math_count'],'math expressions',flush=True)
if args.static_only:
 receipt={'status':'PASS_STATIC_LOCAL','pages':len(pages),'links_checked':n,'broken':bad,'math':m['math_count'],'duplicate_ids':[(p,q.duplicates) for p,q in pages.items() if q.duplicates],'browser_qa':'NOT_RUN','publication':'local_only'}
 (out/'static-receipt.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n',encoding='utf8');print(json.dumps(receipt,ensure_ascii=False),flush=True);raise SystemExit(0)
from playwright.sync_api import sync_playwright
class Handler(http.server.SimpleHTTPRequestHandler):
 def log_message(self,*a):pass
server=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(Handler,directory=str(D)))
threading.Thread(target=server.serve_forever,daemon=True).start();base='http://127.0.0.1:'+str(server.server_port)+'/'
checks=[];journeys=[];pdfs=[]
def expect_result(page,path,n):
 u=urllib.parse.urlsplit(page.url)
 assert u.path.endswith(path),(page.url,path)
 selected=u.fragment or urllib.parse.parse_qs(u.query).get('reader',[''])[0]
 assert selected=='result-'+str(n),(page.url,selected,n)
 assert page.locator('#result-'+str(n)+'[open]').is_visible(),page.url
 assert page.locator('#result-'+str(n)+' .result-body').is_visible(),page.url

try:
 with sync_playwright() as pw:
  browser=pw.chromium.launch(headless=True,**({'channel':args.browser_channel} if args.browser_channel else {}))
  for width,height in ((1440,1000),(390,844)):
   ctx=browser.new_context(viewport={'width':width,'height':height},accept_downloads=True)
   ctx.grant_permissions(['clipboard-read','clipboard-write'],origin=base.rstrip('/'))
   ctx.route('**/*',lambda route:route.continue_() if route.request.url.startswith(base) else route.abort())
   page=ctx.new_page();errors=[];page.on('pageerror',lambda e:errors.append(str(e)))
   for path in main:
    page.goto(base+path,wait_until='load',timeout=20000)
    page.evaluate('document.fonts.ready')
    data=page.evaluate('''() => ({lang:document.documentElement.lang,overflow:document.documentElement.scrollWidth>innerWidth,math:document.querySelectorAll(".katex").length,missingFonts:[...document.fonts].filter(f=>f.status==="error").length,h1:document.querySelectorAll("h1").length})''')
    assert not data['overflow'] and not data['missingFonts'] and data['h1']==1,(path,width,data)
    assert data['math']==pages[path].katex,(path,width,data)
    assert not errors,(path,errors)
    if page.locator('article.manuscript.reader-article-v2').count():
     sidebar=page.evaluate((G/'tools/portal-sidebar-qa.js').read_text(encoding='utf8'))
     assert not sidebar['errors'],(path,width,sidebar['errors'])
     source_html=(D/path).read_text(encoding='utf8')
     topic_markup=re.search(r'<details class="catalogue-topics".*?</details>',source_html,re.S)
     expected=[urllib.parse.urljoin(base+path,re.search(r'href="([^"]+)"',a)[1]) for a in re.findall(r'<a[^>]*class="topic-link"[^>]*>',topic_markup[0])] if topic_markup else []
     assert [x['href'] for x in sidebar['topics']]==expected,(path,width,'topic identity/order')
     data['sidebar_checked']=True
    checks.append({'page':path,'width':width,**data})
    if path in ('index.html','ru/index.html','ru/myerson/index.html','es/domination/index.html','ja/identifying-codes/index.html','zh-Hant/myerson/index.html'):
     page.screenshot(path=str(out/(path.replace('/','-')+'-'+str(width)+'.png')))
   # A concrete end-to-end researcher journey.
   page.goto(base+'myerson/index.html#result-2',wait_until='load')
   page.locator('a[data-language="ru"]').click();page.wait_for_load_state('load');expect_result(page,'/ru/myerson/index.html',2)
   page.locator('.other-langs summary').click();page.locator('a[data-language="es"]').click();page.wait_for_load_state('load');expect_result(page,'/es/myerson/index.html',2)
   page.locator('a[data-language="ru"]').click();page.wait_for_load_state('load')
   a=page.locator('#result-2 a[href*="evidence/"]').first
   a.click();page.wait_for_load_state('load');assert '/evidence/' in page.url and 'lang=ru' in page.url and 'from=result-2' in page.url,page.url
   assert page.locator('.code-line.highlight').count()>0,page.url
   assert not page.evaluate('document.documentElement.scrollWidth>innerWidth'),page.url
   page.screenshot(path=str(out/f'proof-reader-{width}.png'))
   page.locator('[data-portal-back]').click();page.wait_for_load_state('load');expect_result(page,'/ru/myerson/index.html',2)
   citation=page.locator('.article-cite-copy');expected=citation.get_attribute('data-citation')
   citation.click()
   page.wait_for_function('document.querySelector(".article-cite-copy").nextElementSibling.textContent.length>0')
   assert page.evaluate('navigator.clipboard.readText()').replace('\r\n','\n')==expected
   assert page.locator('.article-nav a[href="#history"],.manuscript #history').count()==0
   page.screenshot(path=str(out/f'current-reader-{width}.png'))
   assert not errors,errors
   journeys.append({'width':width,'language_same_result':True,'proof_local_and_return':True,'citation_exact_clipboard':True,'history_ui_absent':True})
   print('BROWSER',width,str(len(main))+' pages and researcher journey passed',flush=True)
   # English-only releases remain reachable from localized catalogues without
   # manufacturing a translated scholarly identity. Test the actual new route.
   work_index=json.loads((D/'research-index.json').read_bytes())
   for work in work_index['works']:
    if set(work['reader_pages'])!={'en'}:continue
    slug=work['id'];page.goto(base+'ru/index.html',wait_until='load')
    page.locator('.paper-list>li[data-work="'+slug+'"] h3 a').click();page.wait_for_load_state('load')
    u=urllib.parse.urlsplit(page.url)
    assert u.path.endswith('/'+slug+'/index.html') and page.locator('html').get_attribute('lang')=='en',page.url
    assert page.locator('.result-entry[open]').count()==0,(slug,'fresh reader results must remain closed')
    assert page.locator('article.manuscript.reader-article-v2').count()==1,(slug,'current shared reader missing')
    assert page.locator('a[data-language]').count()==0
    assert page.locator('meta[name=citation_doi]').count()==int(bool(work['doi']))
    page.locator('.article-nav a[href="#results"]').click()
    count=work['discovery']['statement_count'];assert page.locator('.result-entry').count()==count
    if page.locator('#result-'+str(count)+'[open]').count()==0:
     page.locator('#result-'+str(count)+'>summary').click()
    expect_result(page,'/'+slug+'/index.html',count)
    proof=page.locator('#result-'+str(count)+' a[href*="evidence/"]')
    if proof.count():
     proof.first.click();page.wait_for_load_state('load')
     assert '/evidence/' in page.url and 'from=result-'+str(count) in page.url
     page.locator('[data-portal-back]').click();page.wait_for_load_state('load')
     expect_result(page,'/'+slug+'/index.html',count)
     proof_route='local_evidence_and_return'
    else:
     # Analytic/PDF-only results must point to the exact manuscript and valid page;
     # never manufacture a Lean link just to satisfy the browser journey.
     pdf=page.locator('#result-'+str(count)+' a[href*=".pdf#page="]').first
     if not pdf.count() and slug in {"sierpinski-domination-games","optimal-periodic-domination"}:
      pinned={'sierpinski-domination-games': ('v1', '352a3b63081eefd9429b5513fb9e8ceb211923fc', 'v1'), 'optimal-periodic-domination': ('v1', 'e8834dc26e4a5371d6f5fad6c404bff4136a511c', 'v1')}
      current=canonical_works[slug]["catalogue"]["current_publication"]
      assert (current["version"],current["source_commit"],current["release_tag"])==pinned[slug],(slug,"new FULL reader needs direct proof routes")
      # Historical reader may link the whole manuscript, while the
      # source-pinned scientific topic supplies the exact physical page.
      whole=page.locator('#result-'+str(count)+' a[href$=".pdf"]').first
      assert whole.count(),(slug,count,'missing manuscript link')
      target=urllib.parse.urljoin(page.url,whole.get_attribute('href'))
      rel=urllib.parse.urlsplit(target).path.lstrip('/')
      expected=next(a for a in work['pdfs'] if urllib.parse.urlsplit(a['url']).path.endswith('/'+rel))
      response=ctx.request.get(target)
      assert response.ok and hashlib.sha256(response.body()).hexdigest()==expected['sha256']
      topic=[t for t in (canonical_works[slug].get('topics') or []) if count in t['results']]
      assert len(topic)==1 and topic[0].get('pdf_page'),(slug,count,'missing exact reviewed topic page')
      topic_link=page.locator('.article-topics a.topic-link').filter(has_text=topic[0]['title'])
      assert topic_link.count()==1 and topic_link.is_visible(),(slug,count,'source-pinned topic not accessible')
      topic_link.click();page.wait_for_load_state('load')
      assert urllib.parse.urlsplit(page.url).path.endswith('/'+slug+'/'+topic[0]['slug']+'/index.html'),page.url
      pdf=page.locator('#proof a[href$=".pdf#page='+str(topic[0]['pdf_page'])+'"]').first
      assert pdf.count(),(slug,count,'missing exact topic proof locator')
     assert pdf.count()==1,(slug,count,'missing proof route')
     u=urllib.parse.urljoin(page.url,pdf.get_attribute('href'));v=urllib.parse.urlsplit(u)
     rel=v.path.lstrip('/');expected=next(a for a in work['pdfs'] if urllib.parse.urlsplit(a['url']).path.endswith('/'+rel))
     response=ctx.request.get(u);raw=response.body()
     assert response.ok and hashlib.sha256(raw).hexdigest()==expected['sha256'] and 1<=int(v.fragment.split('=')[1])<=m['pdf_pages'][rel]
     proof_route='exact_manuscript_page'
     if not urllib.parse.urlsplit(page.url).path.endswith('/'+slug+'/index.html'):
      page.goto(base+slug+'/index.html#result-'+str(count),wait_until='load')
     expect_result(page,'/'+slug+'/index.html',count)
    assert page.locator('.article-cite-copy').count()==1,(slug,page.url,'missing citation action')
    citation=page.locator('.article-cite-copy');expected=citation.get_attribute('data-citation')
    citation.click()
    page.wait_for_function('document.querySelector(".article-cite-copy").nextElementSibling.textContent.length>0')
    assert page.evaluate('navigator.clipboard.readText()').replace('\r\n','\n')==expected
    assert not errors,errors
    journeys.append({'width':width,'english_only_work':slug,'catalogue_fallback':True,'proof_route':proof_route,'citation_exact_clipboard':True})
   if 'domination' in m.get('publication_preview',{}) or any(v['tag']=='v4' for v in H['domination']):
    page.goto(base+'ru/domination/index.html#result-4',wait_until='load')
    page.locator('.other-langs summary').click();page.locator('a[data-language="es"]').click();page.wait_for_load_state('load')
    expect_result(page,'/es/domination/index.html',4)
    page.locator('#result-4 a[href*="evidence/"]').first.click();page.wait_for_load_state('load')
    assert '/evidence/' in page.url and 'from=result-4' in page.url and page.locator('.code-line.highlight').count()>0,page.url
    page.locator('[data-portal-back]').click();page.wait_for_load_state('load')
    expect_result(page,'/es/domination/index.html',4);assert not errors
    journeys.append({'width':width,'work':'domination','language_same_result':True,'proof_local_and_return':True})
   ctx.close()
  # Every original PDF is served from the same local origin and matches release SHA-256.
  request=browser.new_context().request
  for slug,versions in H.items():
   for i,version in enumerate(versions):
    for a in version['assets']:
     if not a['name'].endswith('.pdf'):continue
     path=slug+'/'+a['name'] if i==0 and slug not in m.get('publication_preview',{}) else slug+'/history/'+version['tag']+'/'+a['name']
     response=request.get(base+path);raw=response.body()
     assert response.ok and response.headers['content-type'].startswith('application/pdf') and raw.startswith(b'%PDF-') and len(raw)==a['size'] and 'sha256:'+hashlib.sha256(raw).hexdigest()==a['digest'],path
     pdfs.append({'path':path,'sha256':a['digest'].split(':')[1]})
  for slug,p in m.get('publication_preview',{}).items():
   for a in p['assets']:
    path=slug+'/'+(a['name'] if a['name'].endswith('.pdf') else 'preview-files/'+a['name'])
    response=request.get(base+path);raw=response.body()
    assert response.ok and len(raw)==a['size'] and hashlib.sha256(raw).hexdigest()==a['sha256'],path
    if a['name'].endswith('.pdf'):pdfs.append({'path':path,'sha256':a['sha256']})
  browser.close()
finally:server.shutdown();server.server_close()
receipt={'status':'PASS_LOCAL','pages':len(pages),'links_checked':n,'broken':bad,'math':m['math_count'],'duplicate_ids':[(p,q.duplicates) for p,q in pages.items() if q.duplicates],'viewport_checks':checks,'journeys':journeys,'pdfs':pdfs,'publication':'local_only'}
(out/'receipt.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
print('PASS',len(checks),'viewport checks;',len(journeys),'journeys;',len(pdfs),'exact PDF files',flush=True)
