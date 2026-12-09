from pathlib import Path
import functools,http.server,threading,json,re,subprocess
from playwright.sync_api import sync_playwright
G=Path(__file__).resolve().parents[1];D=G/'docs';out=Path(__import__('os').environ['PORTAL_QA_OUT'])/'portal-brand-qa' if __import__('os').environ.get('PORTAL_QA_OUT') else G.parent.parent/'portal-brand-qa';out.mkdir(exist_ok=True)
LANGS=('en','ru','es','ja','zh-Hans','zh-Hant')
WORKS={r['id']:r for r in json.loads((D/'research-index.json').read_bytes())['works']}
SLUGS=tuple(sorted(WORKS,key=lambda slug:WORKS[slug]['work']['datePublished'],reverse=True))
def route(l,slug=''):
 return (l+'/' if l!='en' else '')+(slug+'/' if slug else '')+'index.html'
class H(http.server.SimpleHTTPRequestHandler):
 def log_message(self,*a):pass
server=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(H,directory=str(D)))
threading.Thread(target=server.serve_forever,daemon=True).start();base=f'http://127.0.0.1:{server.server_port}/'
geometry=[];checks=[];shifts=[];contrast=[]
def bbox(p):
 return p.evaluate("""() => Object.fromEntries(['.wordmark','.masthead nav','.masthead nav>a:first-child','.language-switch','.language-switch>a:first-child','.theme-toggle','.works',...Array.from(document.querySelectorAll('.paper-list>li')).map(x=>'[data-work="'+x.dataset.work+'"]')].map(s=>{let e=document.querySelector(s);if(!e)return [s,null];let r=e.getBoundingClientRect();return [s,[Math.round(r.x),Math.round(r.y),Math.round(r.width),Math.round(r.height)]]}))""")
def load(p,path):
 p.goto(base+path,wait_until='load',timeout=20000);p.evaluate('document.fonts.ready')
def check(p,l,path,w,theme):
 assert p.locator('.wordmark').text_content()=='Timur Automation'
 assert p.locator('.site-footer span').first.text_content()=='Timur Automation'
 assert p.locator('html').get_attribute('lang')==l
 assert not p.evaluate('document.documentElement.scrollWidth>innerWidth'),(path,w,theme)
 assert p.evaluate('document.documentElement.dataset.theme==="dark"')==(theme=='dark')
 assert p.locator('.theme-toggle').get_attribute('aria-pressed')==str(theme=='dark').lower()
 if any(s+'/' in path for s in SLUGS):
  assert p.locator('.byline a').text_content()==('Тимур Баходирходжаев' if l=='ru' else 'Timur Bakhodirkhodzhaev')
  if l=='en':assert p.locator('meta[name=citation_author]').get_attribute('content')=='Timur Bakhodirkhodzhaev'
  else:assert p.locator('meta[name=citation_author]').count()==0
 checks.append({'path':path,'width':w,'theme':theme})
def rgb(s):
 return [int(s[i:i+2],16)/255 for i in (1,3,5)]
def lum(s):
 return sum(a*(v/12.92 if v<=.04045 else ((v+.055)/1.055)**2.4) for a,v in zip((.2126,.7152,.0722),rgb(s)))
try:
 with sync_playwright() as pw:
  b=pw.chromium.launch(headless=True)
  for w,h in ((1440,1000),(390,844),(320,780),(768,1000)):
   ctx=b.new_context(viewport={'width':w,'height':h})
   ctx.route('**/*',lambda r:r.continue_() if r.request.url.startswith(base) else r.abort())
   p=ctx.new_page();errors=[];p.on('pageerror',lambda e:errors.append(str(e)))
   for theme in ('light','dark'):
    load(p,'index.html?theme='+theme)
    vals=p.evaluate("""() => Object.fromEntries(['--ink','--muted','--link','--paper','--surface','--accent'].map(k=>[k,getComputedStyle(document.documentElement).getPropertyValue(k).trim()]))""")
    for fg in ('--ink','--muted','--link','--accent'):
     for bg in ('--paper','--surface'):
      a,z=sorted([lum(vals[fg]),lum(vals[bg])]);ratio=(z+.05)/(a+.05);assert ratio>=4.5,(theme,fg,bg,ratio)
      contrast.append({'theme':theme,'fg':fg,'bg':bg,'ratio':round(ratio,2)})
    group=[]
    for l in LANGS:
     path=route(l);load(p,path+'?theme='+theme);check(p,l,path,w,theme)
     order=p.locator('.paper-list>li').evaluate_all('(xs)=>xs.map(x=>x.dataset.work)');assert order==list(SLUGS)
     g=bbox(p);group.append((l,g));geometry.append({'lang':l,'width':w,'theme':theme,'boxes':g})
     if w in (1440,390) and l=='ru':p.screenshot(path=str(out/f'home-{theme}-{w}.png'))
     for slug in SLUGS:
      if l not in WORKS[slug]['reader_pages']:continue
      path=route(l,slug);load(p,path+'?theme='+theme);check(p,l,path,w,theme)
      if w in (1440,390) and l=='ru' and slug=='myerson':
       p.screenshot(path=str(out/f'article-{theme}-{w}.png'))
       p.locator('.article-nav a[href="#results"]').click();p.wait_for_function("document.querySelector('#results').hidden===false")
       p.locator('[data-results="close"]').click()
       p.screenshot(path=str(out/f'outline-{theme}-{w}.png'))
    for k in group[0][1]:
     boxes=[v[k] for _,v in group]
     if any(v is None for v in boxes):continue
     delta=[max(x[i] for x in boxes)-min(x[i] for x in boxes) for i in range(4)]
     shifts.append({'width':w,'theme':theme,'selector':k,'delta':delta})
     assert delta[:2]==[0,0],(w,theme,k,delta)
    print('LAYOUT',w,theme,[(x['selector'],x['delta']) for x in shifts if x['width']==w and x['theme']==theme],flush=True)
   # Test theme persistence, both directions, mode return to selected theorem.
   load(p,'ru/myerson/index.html?theme=light#result-7')
   p.locator('.theme-toggle').click();assert p.locator('html').get_attribute('data-theme')=='dark'
   p.locator('.all-sections').click();p.wait_for_function("location.hash==='#all' && document.querySelectorAll('.paper-text>section[hidden]').length===0")
   assert p.locator('.all-sections').text_content()=='По разделам'
   assert p.locator('.all-sections').get_attribute('href')=='#result-7'
   p.locator('a[data-language=en]').click();p.wait_for_load_state('load')
   assert p.url.endswith('#all') and 'readfrom=result-7' in p.url
   assert p.locator('html').get_attribute('data-theme')=='dark'
   assert p.locator('.all-sections').text_content()=='By section'
   p.locator('.all-sections').click();p.wait_for_function("location.hash==='#result-7' && document.querySelector('#result-7').open")
   assert p.locator('.all-sections').text_content()=='Read in full'
   assert p.locator('.all-sections').get_attribute('href')=='#all'
   p.locator('.theme-toggle').click();assert p.locator('html').get_attribute('data-theme')=='light'
   assert not errors,errors
   ctx.close()
  b.close()
finally:server.shutdown();server.server_close()
receipt={'status':'PASS_LOCAL','checks':checks,'geometry':geometry,'shifts':shifts,'contrast':contrast}
(out/'receipt.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2),encoding='utf8')
print('PASS',len(checks),'theme locale viewport checks',flush=True)
