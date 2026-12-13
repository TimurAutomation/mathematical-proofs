from pathlib import Path
import functools,http.server,threading,subprocess,re,json,statistics,html
from playwright.sync_api import sync_playwright
G=Path(__file__).resolve().parents[1];D=G/'docs';out=Path(__import__('os').environ['PORTAL_QA_OUT'])/'portal-compact-qa' if __import__('os').environ.get('PORTAL_QA_OUT') else G.parent.parent/'portal-compact-qa';out.mkdir(exist_ok=True)
baseline='0d08fb2747de4de37fe5ee1e361a44ff5df686a3'
manifest=json.loads((G/'portal-build-manifest.json').read_text(encoding='utf8'))
index=json.loads((D/'research-index.json').read_bytes());baseurl=index['site']
reader_paths={u.removeprefix(baseurl)+'index.html':r for r in index['works'] for u in r['reader_pages'].values()}
short=json.loads((G/'tools/portal-english-works.json').read_bytes())
# Verify unchanged mathematical statements, including math markup and original links.
preserved=0
for row in manifest['reader_pages']:
 p=row['page']
 if 'identifying-codes/' in p:continue
 if reader_paths[p]['id'] in short:
  # New work has no historical DOM; source-statement equality is checked by
  # portal-discovery-qa against its exact released reader, not invented history.
  assert row['statements']==short[reader_paths[p]['id']]['statement_count'];continue
 old=subprocess.check_output(['git','-C',str(G),'show',baseline+':docs/'+p]).decode('utf8')
 new=(D/p).read_text(encoding='utf8')
 old=old.split('<section id="results">',1)[1].split('</section>',1)[0]
 new=new.split('<section id="results">',1)[1].split('</section>',1)[0]
 starts=list(re.finditer(r'<h3 id="result-(\d+)">(\d+)\.\s*(.*?)</h3>',old,re.S))
 entries=list(re.finditer(r'<details class="result-entry" id="result-(\d+)"(?: open)?><summary><h3><span class="result-number">(\d+)</span><span class="result-title">(.*?)</span></h3></summary><div class="result-body">(.*?)</div></details>',new,re.S))
 assert len(starts)==len(entries)==row['statements'],p
 for i,(a,b) in enumerate(zip(starts,entries)):
  original=old[a.end():starts[i+1].start() if i+1<len(starts) else len(old)]
  assert a[1]==a[2]==b[1]==b[2] and a[3]==b[3] and original==b[4],(p,a[1])
  preserved+=1
print('EXACT statement headings and bodies preserved:',preserved,flush=True)
class H(http.server.SimpleHTTPRequestHandler):
 def log_message(self,*a):pass
server=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(H,directory=str(D)))
threading.Thread(target=server.serve_forever,daemon=True).start();base=f'http://127.0.0.1:{server.server_port}/'
checks=[];measure=[]
def wait_section(page,section):
 page.wait_for_function("(id)=>[...document.querySelectorAll('.paper-text>section:not([hidden])')].map(e=>e.id).join(',')===id",arg=section)
try:
 with sync_playwright() as pw:
  b=pw.chromium.launch(headless=True)
  for width,height in ((1440,1000),(390,844)):
   ctx=b.new_context(viewport={'width':width,'height':height})
   ctx.route('**/*',lambda route:route.continue_() if route.request.url.startswith(base) else route.abort())
   p=ctx.new_page()
   for path in [x for x in manifest['generated_pages'] if '/evidence/' not in x]:
    p.goto(base+path,wait_until='load')
    p.evaluate('document.fonts.ready')
    lang=p.locator('html').get_attribute('lang')
    times=p.locator('time[datetime]').evaluate_all("(xs)=>xs.map(x=>[x.getAttribute('datetime'),x.textContent.trim()])")
    assert times and all(re.fullmatch(r'2026-\d\d-\d\d',d) and d!=label and not re.fullmatch(r'\d+-\d+-\d+',label) for d,label in times),(path,times)
    if path in reader_paths:
     work=reader_paths[path]
     p.wait_for_function("document.documentElement.classList.contains('reader-full')")
     assert p.locator('.article-nav a[aria-current=location]').get_attribute('href')=='#abstract'
     assert p.locator('.paper-aside .article-facts').is_visible()
     p.locator('.article-nav a[href=\"#abstract\"]:not(.all-sections)').click();wait_section(p,'abstract')
     if work['doi']:
      assert p.locator('.article-doi a').count()==1
      assert p.locator('.article-doi a').get_attribute('href')==work['doi']['url']
     else:assert p.locator('.article-doi a').count()==0
     p.locator('.article-nav a[href="#results"]').click();wait_section(p,'results')
     if work['id']!='identifying-codes':
      entries=p.locator('.result-entry')
      nums=entries.locator('.result-number').all_text_contents()
      assert nums==[str(x) for x in range(1,len(nums)+1)],(path,nums)
      assert len(nums)==work['discovery']['statement_count']
      xs=entries.locator('.result-number').evaluate_all("(xs)=>xs.map(x=>Math.round(x.getBoundingClientRect().left))")
      assert len(set(xs))==1,(path,xs)
      assert p.locator('.result-entry[open]').count()==1
      assert not p.evaluate('document.documentElement.scrollWidth>innerWidth')
     checks.append({'path':path,'width':width,'dates':times,'result_numbers_aligned':True})
   for path in ('ru/myerson/index.html','domination/index.html'):
    p.goto(base+path,wait_until='load');p.locator('.article-nav a[href=\"#abstract\"]:not(.all-sections)').click();wait_section(p,'abstract')
    compact=p.evaluate('document.documentElement.scrollHeight')
    p.locator('.all-sections[href="#all"]').click()
    p.wait_for_function("document.querySelectorAll('.paper-text>section[hidden]').length===0")
    full=p.evaluate('document.documentElement.scrollHeight')
    assert full>compact*1.5,(path,width,compact,full)
    p.locator('.article-nav a[href="#results"]').click();wait_section(p,'results')
    assert p.locator('.result-entry[open]').count()==1
    p.locator('[data-results="close"]').click();assert p.locator('.result-entry[open]').count()==0
    p.locator('#result-7>summary').click();p.wait_for_function("location.hash==='#result-7'")
    assert p.locator('#result-7').get_attribute('open') is not None
    p.screenshot(path=str(out/(path.replace('/','-')+f'-result7-{width}.png')))
    p.locator('[data-results="open"]').click();assert p.locator('.result-entry[open]').count()==p.locator('.result-entry').count()
    p.locator('[data-results="close"]').click()
    p.locator('#result-7>summary').click();p.wait_for_function("location.hash==='#result-7'")
    lang='en' if path.startswith('ru/') else 'ru'
    p.locator('a[data-language="'+lang+'"]').click();p.wait_for_load_state('load');wait_section(p,'results')
    assert p.url.endswith('#result-7') and p.locator('#result-7').get_attribute('open') is not None
    for target in ('verification','materials','citation','history','abstract'):
     p.locator('.article-nav a[href="#'+target+'"]').click();wait_section(p,target)
     assert p.locator('.article-nav a[aria-current=location]').get_attribute('href')=='#'+target
    p.locator('.article-nav a[href="#materials"]').click();wait_section(p,'materials')
    p.locator('#materials a[href="#rights"]').click();wait_section(p,'rights')
    assert p.locator('.article-nav a[aria-current=location]').get_attribute('href')=='#materials'
    p.locator('#rights a[href="#materials"]').click();wait_section(p,'materials')
    measure.append({'path':path,'width':width,'compact_px':compact,'full_px':full,'reduction_pct':round(100*(1-compact/full),1)})
   p.goto(base+'ru/myerson/index.html#results');wait_section(p,'results')
   p.locator('[data-results="close"]').click();p.screenshot(path=str(out/f'ru-myerson-outline-{width}.png'))
   p.goto(base+'ru/index.html');p.screenshot(path=str(out/f'ru-home-{width}.png'))
   ctx.close()
  # Without JavaScript, the whole article remains available and native disclosures work.
  ctx=b.new_context(java_script_enabled=False)
  p=ctx.new_page();p.goto(base+'ru/myerson/index.html#results')
  assert p.locator('.paper-text>section[hidden]').count()==0
  p.locator('#result-7>summary').click();assert p.locator('#result-7').get_attribute('open') is not None
  ctx.close();b.close()
finally:server.shutdown();server.server_close()
receipt={'status':'PASS_LOCAL','preserved_statement_bodies':preserved,'locale_viewport_checks':checks,'reading_height_comparison':measure,'no_js':True}
(out/'compact-receipt.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2),encoding='utf8')
print('PASS',len(checks),'localized article layout checks',json.dumps(measure,ensure_ascii=False),flush=True)
