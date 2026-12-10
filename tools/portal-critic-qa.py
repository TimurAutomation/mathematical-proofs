from pathlib import Path
import functools,http.server,threading,json,urllib.parse
from xml.etree import ElementTree as ET
from playwright.sync_api import sync_playwright
G=Path(__file__).resolve().parents[1];D=G/'docs';out=Path(__import__('os').environ['PORTAL_QA_OUT'])/'portal-critic-qa' if __import__('os').environ.get('PORTAL_QA_OUT') else G.parent.parent/'portal-final-critic-qa';out.mkdir(exist_ok=True)
class H(http.server.SimpleHTTPRequestHandler):
 def log_message(self,*a):pass
 def send_error(self,code,message=None,explain=None):
  if code!=404:return super().send_error(code,message,explain)
  body=(D/'404.html').read_bytes();self.send_response(404);self.send_header('Content-Type','text/html; charset=utf-8');self.send_header('Content-Length',str(len(body)));self.end_headers();self.wfile.write(body)
server=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(H,directory=str(D)))
threading.Thread(target=server.serve_forever,daemon=True).start();base=f'http://127.0.0.1:{server.server_port}/'
checks=[]
def passed(w,label):checks.append({'width':w,'check':label})
try:
 with sync_playwright() as pw:
  b=pw.chromium.launch()
  for w,h in ((390,844),(1440,1000)):
   ctx=b.new_context(viewport={'width':w,'height':h})
   p=ctx.new_page();errors=[];p.on('pageerror',lambda e:errors.append(str(e)))
   p.goto(base+'ru/myerson/index.html#result-7')
   p.locator('[data-results="close"]').click()
   assert p.url.endswith('#results') and p.locator('.result-entry[open]').count()==0,p.url
   p.locator('a[data-language=en]').click();p.wait_for_load_state('load')
   assert p.url.endswith('#results') and p.locator('.result-entry[open]').count()==0,p.url
   p.reload();assert p.locator('.result-entry[open]').count()==0
   passed(w,'collapse all survives language and reload')
   p.goto(base+'ru/myerson/index.html#result-7')
   p.locator('.all-sections').click();p.wait_for_function("location.hash==='#all'")
   assert p.locator('.all-sections').get_attribute('href')=='#result-7'
   p.reload();p.wait_for_load_state('load')
   assert p.locator('.all-sections').get_attribute('href')=='#result-7',p.url
   p.locator('.all-sections').click();p.wait_for_function("location.hash==='#result-7'")
   assert p.locator('#result-7').get_attribute('open') is not None
   passed(w,'continuous mode return survives reload')
   p.locator('.skip').focus();p.keyboard.press('Enter')
   assert p.url.endswith('#result-7') and p.locator('#results:not([hidden])').count()==1
   assert p.locator('#results').evaluate('(e)=>document.activeElement===e')
   passed(w,'keyboard skip retains current section')
   p.locator('.all-sections').click();p.wait_for_function("location.hash==='#all'")
   a=p.locator('#result-1 a[href*="evidence/"]').first
   a.click();p.wait_for_load_state('load')
   assert 'mode=full' in p.url and 'from=result-1' in p.url and 'readfrom=result-7' in p.url,p.url
   p.locator('[data-portal-back]').click();p.wait_for_load_state('load')
   assert p.url.endswith('#all') and p.locator('.all-sections').get_attribute('href')=='#result-7',p.url
   assert p.locator('.paper-text>section[hidden]').count()==0
   p.locator('.all-sections').click();p.wait_for_function("location.hash==='#result-7'")
   passed(w,'continuous mode survives proof round trip')
   p.goto(base+'ru/myerson/index.html#result-7')
   p.locator('.all-sections').click();p.wait_for_function("location.hash==='#all'")
   p.locator('a[data-language=en]').click();p.wait_for_load_state('load')
   assert p.locator('.all-sections').get_attribute('href')=='#result-7' and p.url.endswith('#all')
   p.locator('.all-sections').click();p.wait_for_function("location.hash==='#result-7'")
   passed(w,'mode and theorem survive language change')
   response=p.goto(base+'ru/missing/nested/page.html')
   assert response.status==404
   assert p.locator('h1').text_content()=='Page not found'
   assert not p.evaluate('document.documentElement.scrollWidth>innerWidth')
   p.locator('#home-ru').click();p.wait_for_load_state('load')
   assert p.url.endswith('/ru/index.html') and p.locator('html').get_attribute('lang')=='ru'
   passed(w,'404 returns to catalogue')
   assert not errors,errors
   ctx.close()
  p=b.new_page(viewport={'width':390,'height':844})
  p.goto((D/'ru/myerson/index.html').as_uri()+'#result-7')
  p.locator('.all-sections').click();p.wait_for_function("location.hash==='#all'");p.reload()
  assert p.locator('.all-sections').get_attribute('href')=='#result-7'
  p.locator('.all-sections').click();p.wait_for_function("location.hash==='#result-7'")
  passed(390,'file-origin full-mode reload')
  p.locator('[data-results="close"]').click();p.wait_for_function("location.hash==='#results'")
  p.locator('a[data-language=en]').click();p.wait_for_load_state('load');assert p.locator('.result-entry[open]').count()==0
  passed(390,'file-origin collapsed language change')
  p.goto((D/'404.html').as_uri());p.locator('#home-ru').click();assert p.locator('html').get_attribute('lang')=='ru'
  passed(390,'file-origin 404 return')
  b.close()
finally:server.shutdown();server.server_close()
ns={'s':'http://www.sitemaps.org/schemas/sitemap/0.9','h':'http://www.w3.org/1999/xhtml'}
urls=ET.parse(D/'sitemap.xml').getroot().findall('s:url',ns)
site_index=json.loads((D/'research-index.json').read_bytes());root_languages=json.loads((G/'tools/portal-locales.json').read_bytes())
topics=json.loads((D/'topics.json').read_bytes())['topics']
assert len(urls)==len(root_languages)+sum(len(w['reader_pages']) for w in site_index['works'])+len(topics)
basepub='https://timurautomation.github.io/mathematical-proofs/'
roots={l:basepub+('' if l=='en' else l+'/') for l in root_languages}
expected={url:{**roots,'x-default':roots['en']} for url in roots.values()}
for work in site_index['works']:
 pages=work['reader_pages'];expected.update({url:{**pages,'x-default':pages['en']} for url in pages.values()})
for topic in topics:
 expected[topic['url']]={'en':topic['url'],'x-default':topic['url']}
assert {u.find('s:loc',ns).text for u in urls}==set(expected)
for u in urls:
 links=u.findall('h:link',ns);loc=u.find('s:loc',ns).text;assert len(links)==len(expected[loc]) and {v.get('hreflang'):v.get('href') for v in links}==expected[loc]
m=json.loads((G/'portal-build-manifest.json').read_text(encoding='utf8'))
integrity=__import__('importlib').import_module('portal-integrity');integrity.run(G)
(out/'edge-receipt.json').write_text(json.dumps({'status':'PASS_LOCAL','checks':checks,'sitemap':len(urls),'indexing_profile':m['discovery']['indexing']},indent=2),encoding='utf8')
print('PASS',len(checks),'edge-case browser journeys;',len(urls),'sitemap URLs; indexing profile verified',flush=True)
