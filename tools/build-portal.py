from pathlib import Path, PurePosixPath
import argparse, base64, hashlib, html, json, posixpath, re, shutil, subprocess, urllib.parse
from markdown_it import MarkdownIt
from pypdf import PdfReader
import importlib
scholarly=importlib.import_module('portal-scholarly')
discovery=importlib.import_module('portal-discovery')
integrity=importlib.import_module('portal-integrity')
ORCID='0009-0009-0068-8582'

G=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser()
parser.add_argument('--inputs',type=Path,default=G.parent.parent/'portal-build-vendor')
parser.add_argument('--source-root',type=Path,default=G.parent)
parser.add_argument('--offline',action='store_true',help='fail on missing immutable local source; never fetch own paper bytes during rebuild')
parser.add_argument('--indexing-profile',choices=('preview','release'),default='preview',help='local build only; release permits indexing of primary pages, never deploys')
args=parser.parse_args(); V=args.inputs.resolve(); SRC=args.source_root.resolve(); D=G/'docs'
if args.indexing_profile=='release' and not args.offline:parser.error('release profile requires --offline')
indexing='release_primary_indexable' if args.indexing_profile=='release' else 'preview_noindex'
def rd(p):return json.loads(p.read_text(encoding='utf-8-sig'))
def write(p,s):
 p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s,encoding='utf8',newline='\n')
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def sha(b):return hashlib.sha256(b).hexdigest()
def blobsha(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def gh(endpoint):
 if args.offline:raise RuntimeError('Missing local source in offline portal build: '+endpoint)
 return json.loads(subprocess.check_output(['gh','api',endpoint],timeout=30))
L=rd(G/'tools/portal-locales.json'); langs=list(L); native={'en':'English','ru':'Русский','es':'Español','ja':'日本語','zh-Hans':'简体中文','zh-Hant':'繁體中文'}
author='Timur Bakhodirkhodzhaev'; brand='Timur Automation'; author_ru='Тимур Баходирходжаев'; site='https://timurautomation.github.io/mathematical-proofs/'
H=rd(G/'tools/portal-release-history.json'); EXTRA=rd(G/'tools/portal-context.json'); catalogue=rd(G/'research-index.json')
C={
'myerson':{'w':'M10','repo':'myerson-permutation-matrix-support','first':'2026-12-03','public':'2026-12-03','rev':'2026-12-08','version':'1.0.3','doi':'10.5281/zenodo.24794302','tag':'v1.0.3','oldref':'b1d1a4f1acd0dc540c913b27926575a30f75965c','ref':'d5090e95d5479057b20c24ab39fd340489c92ac3','reader':'translations/README.{}.md','pdfs':{'Article.en.pdf':'Article.en.pdf','translations/Article.ru.pdf':'Article.ru.pdf','Supplement.en.pdf':'Supplement.en.pdf','translations/Supplement.ru.pdf':'Supplement.ru.pdf'},'docs':[('VERIFICATION.md',0)],'history':[('1.0.0','2026-12-03','v1.0.0'),('1.0.1','2026-12-03','v1.0.1'),('1.0.2','2026-12-03','v1.0.2'),('1.0.3','2026-12-08','v1.0.3')]},
'domination':{'w':'M11','repo':'domination-in-perforated-grids','first':'2026-11-30','public':'2026-12-03','rev':'2026-12-08','version':'v3','doi':'10.5281/zenodo.24794960','tag':'v3-manuscript-20261208','oldref':'d16d6d9aad2aff3b7ff8428931f9342cad479f81','ref':'f2fd4612909b33a6b9c7dc2a5bb011b0df37e36e','reader':'publication/readers/README.{}.md','pdfs':{'publication/unified/article.pdf':'Article.en.pdf','publication/ru/article.ru.pdf':'Article.ru.pdf'},'docs':[('publication/PUBLIC-CITATION-INDEX.md',1),('publication/FORMAL-STATEMENT-INDEX.md',2),('publication/FORMAL-DEPENDENCY-INDEX.md',3),('publication/VERIFICATION-SUPPLEMENT.md',4),('publication/census/README.md',5)],'history':[('1.0.0','2026-12-01','v1.0.0'),('1.1.0','2026-12-03','v1.1.0'),('1.1.1','2026-12-03','v1.1.1'),('3','2026-12-03','v3'),('3 · 2026-12-08','2026-12-08','v3-manuscript-20261208')]},
'identifying-codes':{'w':'M7','repo':'identifying-codes-archimedean','first':'2026-11-29','public':'2026-11-29','rev':'2026-11-29','version':'1.0.0','tag':'v1.0.0','ref':'2f358e09c24d79ef5107532e25eb300a4276f45a','pdfs':{'paper.pdf':'paper.pdf'},'docs':[('supplement/README.md',0),('README.md',1)],'history':[('1.0.0','2026-11-29','v1.0.0')]}
}
short_works=rd(G/'tools/portal-english-works.json')
for slug,c in short_works.items():
 assert slug not in C and c['english_only'] and c['languages']==['en']
 C[slug]=c
 scholarly.SOURCE[c['w']]={'en':c['manuscript_source']};scholarly.MSC[c['w']]=c['msc']
def work_langs(slug):return C[slug].get('languages',langs) if slug else langs
for slug,c in C.items():c['slug']=slug;c['url']='https://github.com/TimurAutomation/'+c['repo'];c['release']=c['url']+'/releases/tag/'+c['tag']
assert catalogue['schema']=='research-portfolio/2'
for slug,c in C.items():
 row=next(x for x in catalogue['projects'] if x['id']==c['repo'])
 current=row['current_publication']
 assert (row['release'],row['doi'],current['release_tag'],current['release_url'],current['source_commit'],current['version'],current['first_public_article_date'])==(c['tag'],c.get('doi'),c['tag'],c['release'],c['ref'],c['version'],c['public'])
 assert current['landing_status']=='local_candidate_not_deployed'
registration=rd(G/'tools/portal-doi-registration.json')
assert registration['schema']=='timur-automation/registered-publication-identities/v1'
integrity.catalogue_rows(catalogue,H,registration['works'])
for slug,c in C.items():
 d=registration['works'].get(slug)
 if d:
  row=next(x['current_publication'] for x in catalogue['projects'] if x['id']==c['repo'])
  c['registration']=scholarly.bind_registration(c,d,row)
 elif c.get('doi'):raise ValueError('Unverified DOI identity for '+slug)
trees={}; sources={}; inputs={}
for c in C.values():
 w=c['w'];ref=c['ref']
 if c.get('english_only'):
  p=V/(w+'-tree.json')
  if not p.exists():
   x=gh('repos/TimurAutomation/'+c['repo']+'/git/trees/'+ref+'?recursive=1');assert not x['truncated'];write(p,json.dumps({'ref':ref,'blobs':{e['path']:e['sha'] for e in x['tree'] if e['type']=='blob'}}))
  j=rd(p);assert j['ref']==ref;trees[(w,ref)]=j['blobs']
 elif w=='M7':
  p=V/'M7-tree.json'
  if not p.exists():
   x=gh('repos/TimurAutomation/'+c['repo']+'/git/trees/'+ref+'?recursive=1');assert not x['truncated'];write(p,json.dumps({'ref':ref,'blobs':{e['path']:e['sha'] for e in x['tree'] if e['type']=='blob'}}))
  j=rd(p);assert j['ref']==ref;trees[(w,ref)]=j['blobs']
 else:
  for suffix,ref in [('-current',ref),('',c['oldref'])]:
   p=V/(w+suffix+'-tree.json')
   if not p.exists():
    x=gh('repos/TimurAutomation/'+c['repo']+'/git/trees/'+ref+'?recursive=1');assert not x['truncated'];write(p,json.dumps({'ref':ref,'blobs':{e['path']:e['sha'] for e in x['tree'] if e['type']=='blob'}}))
   j=rd(p);assert j['ref']==ref;trees[(w,ref)]=j['blobs']
def get(c,ref,name):
 k=(c['w'],ref,name)
 if k in sources:return sources[k]
 expected=trees[(c['w'],ref)][name];p=V/'blobs'/expected;raw=None
 if p.is_file():raw=p.read_bytes()
 elif (D/c['slug']/'evidence/raw'/ref[:12]/name).is_file() and blobsha((D/c['slug']/'evidence/raw'/ref[:12]/name).read_bytes())==expected:raw=(D/c['slug']/'evidence/raw'/ref[:12]/name).read_bytes()
 elif c['w']=='M7' and (V/'M7'/name).is_file():raw=(V/'M7'/name).read_bytes()
 elif c['w']!='M7':
  q=SRC/c['w']/name
  if q.is_file() and blobsha(q.read_bytes())==expected:raw=q.read_bytes()
  else:
   r=subprocess.run(['git','-C',str(SRC/c['w']),'show','HEAD:'+name],capture_output=True,timeout=10)
   if r.returncode==0 and blobsha(r.stdout)==expected:raw=r.stdout
 if raw is None or blobsha(raw)!=expected:
  j=gh('repos/TimurAutomation/'+c['repo']+'/git/blobs/'+expected)
  raw=base64.b64decode(j['content']);assert j['sha']==expected
 assert blobsha(raw)==expected,(c['w'],ref,name)
 put(p,raw);sources[k]=raw;inputs['/'.join(k)]={'git_blob':expected,'sha256':sha(raw),'bytes':len(raw)}
 return raw
def text(c,ref,name):return get(c,ref,name).decode('utf-8-sig')
def route(lang,slug=''):
 return ('%s/'%lang if lang!='en' else '')+(slug+'/' if slug else '')+'index.html'
def relative(current,target):return posixpath.relpath(target,posixpath.dirname(current) or '.')
def E(x):return html.escape(str(x),quote=True)
def link(current,target,label,attrs=''):
 u=target if target.startswith(('https://','http://','mailto:','#')) else relative(current,target)
 return f'<a href="{E(u)}"{attrs}>{E(label)}</a>'
def puburl(path):return site+path.removesuffix('index.html')
from datetime import date as ISODate
MONTHS={
'en':('January February March April May June July August September October November December'.split(),'Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split()),
'ru':('января февраля марта апреля мая июня июля августа сентября октября ноября декабря'.split(),'янв. февр. мар. апр. мая июня июля авг. сент. окт. нояб. дек.'.split()),
'es':('enero febrero marzo abril mayo junio julio agosto septiembre octubre noviembre diciembre'.split(),'ene. feb. mar. abr. may. jun. jul. ago. sept. oct. nov. dic.'.split())
}
READING={
'en':('Expand all','Collapse all','Statements','Registered DOI','Research details','View abstract','Download PDF'),
'ru':('Раскрыть все','Свернуть все','Утверждения','Зарегистрированный DOI','Сведения о работе','К аннотации','Скачать PDF'),
'es':('Expandir todo','Contraer todo','Enunciados','DOI registrado','Datos del estudio','Ver resumen','Descargar PDF'),
'ja':('すべて展開','すべて閉じる','主張','登録済み DOI','研究情報','概要を見る','PDF をダウンロード'),
'zh-Hans':('全部展开','全部收起','命题','已注册 DOI','研究信息','查看摘要','下载 PDF'),
'zh-Hant':('全部展開','全部收合','命題','已註冊 DOI','研究資訊','查看摘要','下載 PDF')
}
def date(d,lang,short=False):
 v=ISODate.fromisoformat(d)
 if lang in ('ja','zh-Hans','zh-Hant'):
  label=('' if short else str(v.year)+'年')+f'{v.month}月{v.day}日'
 elif lang=='es':
  label=f'{v.day} {MONTHS[lang][1][v.month-1]}' if short else f'{v.day} de {MONTHS[lang][0][v.month-1]} de {v.year}'
 else:
  label=f'{v.day} {MONTHS[lang][int(short and lang!='ru')][v.month-1]}'+('' if short else f' {v.year}')
 return f'<time datetime="{d}">{E(label)}</time>'
def compact_results(s,n,lang):
 # Keep each statement body byte-for-byte; only the heading presentation and
 # native disclosure wrapper change. Fail if source numbering is inconsistent.
 pat=r'<h3 id="result-(\d+)">(\d+)\.\s*(.*?)</h3>'
 headings=list(re.finditer(pat,s,re.S))
 assert len(headings)==n and [int(m[1]) for m in headings]==list(range(1,n+1))
 assert all(m[1]==m[2] for m in headings)
 prefix=s[:headings[0].start()]
 parts=[]
 for i,m in enumerate(headings):
  body=s[m.end():headings[i+1].start() if i+1<n else len(s)]
  parts.append(f'<details class="result-entry" id="result-{m[1]}"'+(' open' if i==0 else '')+f'><summary><h3><span class="result-number">{m[1]}</span><span class="result-title">{m[3]}</span></h3></summary><div class="result-body">'+body+'</div></details>')
 expand,collapse,label,*_=READING[lang]
 controls=f'<div class="result-toolbar"><span>{n} · {E(label)}</span><div><button type="button" data-results="open">{E(expand)}</button><button type="button" data-results="close">{E(collapse)}</button></div></div>'
 return prefix+controls+'<div class="result-list">'+''.join(parts)+'</div>'

MODE_LABELS={'en':('Read in full','By section','Switch color theme'),'ru':('Читать целиком','По разделам','Переключить тему'),'es':('Leer completo','Por sección','Cambiar tema'),'ja':('通読','セクション別','配色を切り替える'),'zh-Hans':('阅读全文','按章节','切换主题'),'zh-Hant':('閱讀全文','按章節','切換主題')}
def author_display(lang):return author_ru if lang=='ru' else author
def locale_nav(current,lang,slug):
 def l(code,label):return link(current,route(code,slug),label,' data-language="'+code+'" lang="'+code+'"'+(' aria-current="page"' if lang==code else ''))
 return '<div class="language-switch" aria-label="'+E(L[lang]['langs'])+'">'+l('en','EN')+l('ru','RU')+'<details class="other-langs"><summary aria-label="'+E(L[lang]['other'])+'">'+'<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.5" aria-hidden="true"><circle cx="12" cy="12" r="9"/><ellipse cx="12" cy="12" rx="4" ry="9"/><path d="M3 12h18"/></svg><span aria-hidden="true">⌄</span></summary><div>'+''.join(l(x,native[x]) for x in langs if x not in ('en','ru'))+'</div></details></div>'
def header(current,lang,title,slug='',article=False,locales=True):
 t=L[lang];meta=''
 if locales:
  meta='<link rel="canonical" href="'+puburl(current)+'">'+''.join(f'<link rel="alternate" hreflang="{l}" href="{puburl(route(l,slug))}">' for l in work_langs(slug))+f'<link rel="alternate" hreflang="x-default" href="{puburl(route("en",slug))}">'
 if locales:meta+='<meta name="description" content="'+E((C[slug]['summary'] if C[slug].get('english_only') else t[C[slug]['w'].lower()]) if article else t['intro'])+'">'
 if article:
  c=C[slug];work=scholarly.work_record(c,titles,site,author,ORCID)
  ld={'@context':'https://schema.org',**work} if lang=='en' else {'@context':'https://schema.org','@type':'WebPage','@id':puburl(current)+'#reader','name':title,'url':puburl(current),'inLanguage':lang,'about':{'@id':work['@id']},'isPartOf':{'@type':'WebSite','url':site,'name':brand}}
  meta+='<script type="application/ld+json">'+json.dumps(ld,ensure_ascii=False).replace('<','\\u003c')+'</script>'
  if lang=='en':
   fields={'citation_title':titles[slug]['en'],'citation_author':author,'citation_publication_date':(c['registration']['registered_utc'][:10] if c.get('registration') else c['public']).replace('-','/'),'citation_pdf_url':work['encoding']['contentUrl'],'citation_language':'en'}
   if c.get('registration'):fields['citation_doi']=c['registration']['doi']
   if c['scholarly']['keywords'].get('en'):fields['citation_keywords']='; '.join(c['scholarly']['keywords']['en'])
   meta+='\n'+''.join(f'<meta name="{key}" content="{E(val)}">' for key,val in fields.items())
  meta+=discovery.head(c,lang,site,ORCID,current,relative)
  meta+='<meta property="og:type" content="article"><meta property="og:title" content="'+E(title)+'"><meta property="og:description" content="'+E(c['summary'] if c.get('english_only') else t[c['w'].lower()])+'"><meta property="og:url" content="'+E(puburl(current))+'">'
 if locales:meta+='<link rel="alternate" type="application/atom+xml" title="Research updates" href="'+relative(current,'atom.xml')+'"><link rel="describedby" type="application/json" href="'+relative(current,'research-index.json')+'">'
 return f'<!doctype html>\n<html lang="{lang}"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><meta name="robots" content="{integrity.robots_policy(indexing,locales)}"><title>{E(title)} | {brand}</title>{meta}<link rel="stylesheet" href="{relative(current,"vendor/katex/katex.min.css")}"><link rel="stylesheet" href="{relative(current,"style.css")}"><link rel="stylesheet" href="{relative(current,"portal.css")}"><link rel="stylesheet" href="{relative(current,"reading-design.css")}"><script src="{relative(current,"theme-init.js")}"></script><script defer src="{relative(current,"portal.js")}"></script></head><body><a class="skip" href="#content">{E(t["skip"])}</a><header class="site-header"><div class="shell masthead"><a class="wordmark" href="{relative(current,route(lang))}">{brand}</a><nav aria-label="{E(t["search"])}">{link(current,route(lang),t["search"])} <a href="https://orcid.org/0009-0009-0068-8582">ORCID</a></nav>{locale_nav(current,lang,slug) if locales and len(work_langs(slug))>1 else ""}<button class="theme-toggle" type="button" aria-label="{E(MODE_LABELS[lang][2])}" title="{E(MODE_LABELS[lang][2])}" aria-pressed="false"><span aria-hidden="true">☾</span></button></div></header><main id="content" class="shell">'
def footer(lang):return '</main><footer class="shell site-footer"><span>'+brand+'</span><span>'+E(L[lang]['scope'])+'</span></footer></body></html>\n'
def section(key,title,body):return f'<section id="{key}"><h2>{E(title)}</h2>{body}</section>'
def listlinks(current,items):return '<ul class="resource-list">'+''.join('<li>'+link(current,u,l)+'</li>' for u,l in items)+'</ul>'
def pdf_link(c,pdf):return c['slug']+'/'+pdf
math=[];pending={};generated={};reader_stats=[];link_notes=[]
def protect(s):
 tick=chr(96);pattern=r'(?ms)('+tick+r'{3}.*?'+tick+r'{3}|~~~.*?~~~|'+tick+r'[^'+tick+r'\n]+'+tick+r')|\$\$(.*?)\$\$|(?<!\\)\$(?!\$)([^\n$]+?)(?<!\\)\$'
 def sub(m):
  if m[1]:return m[0]
  formula=m[2] if m[2] is not None else m[3]
  key=f'PORTALMATH{len(math):07d}TOKEN'
  math.append({'key':key,'tex':formula.strip(),'display':m[2] is not None});return key
 return re.sub(pattern,sub,s)
md=MarkdownIt('commonmark',{'html':False,'linkify':False}).enable('table')
def evidence(c,ref,n):
 n=n.replace('\\','/');assert n and not n.startswith('/') and '..' not in PurePosixPath(n).parts
 path=c['slug']+'/evidence/'+ref[:12]+'/'+n.rstrip('/')+('/index.html' if n.endswith('/') else '.html')
 pending[path]=(c,ref,n);return path
def resolve(c,ref,name,cur,url,lang):
 u=urllib.parse.urlsplit(url)
 if u.scheme in ('http','https'):
  if u.netloc=='doi.org' and u.path.strip('/') in (c.get('doi'),c.get('reserved_doi')):
   return c['registration']['doi_url'] if c.get('registration') else relative(cur,route(lang,c['slug']))+'#citation'
  prefix='/TimurAutomation/'+c['repo']+'/'
  if u.netloc=='github.com' and u.path.startswith(prefix+'blob/'):
   m=re.match(re.escape(prefix)+r'blob/([^/]+)/(.+)',u.path);rr,nn=m.groups()
   if (c['w'],rr) in trees and nn in trees[(c['w'],rr)]:
    path=evidence(c,rr,nn);return relative(cur,path)+('#'+u.fragment if u.fragment else '')
  if u.netloc=='github.com' and u.path.startswith(prefix+'releases/tag/') and name.startswith(('translations/','publication/readers/')):return '#history'
  return url
 if url.startswith('#'):return url
 path=posixpath.normpath(posixpath.join(posixpath.dirname(name),urllib.parse.unquote(u.path)))
 if u.path.endswith('/'):path+='/'
 if not path or path=='..' or path.startswith('../'):raise ValueError((name,url))
 m=re.search(r'(?:^|/)README\.(en|ru|es|ja|zh-Hans|zh-Hant)\.md$',path)
 if m:return relative(cur,route(m[1],c['slug']))+('#'+u.fragment if u.fragment else '')
 if path in c['pdfs']:
  dst=pdf_link(c,c['pdfs'][path]);expected=trees[(c['w'],ref)].get(path)
  if expected and blobsha((D/dst).read_bytes())!=expected:
   # Exact matching historical released PDF can be read locally; never substitute different bytes.
   old=next((q for q in (D/c['slug']/'history').rglob('*.pdf') if blobsha(q.read_bytes())==expected),None)
   if old:return relative(cur,old.relative_to(D).as_posix())+('#'+u.fragment if u.fragment else '')
   link_notes.append((cur,path,'historical pdf'));return c['url']+'/blob/'+ref+'/'+path+('#'+u.fragment if u.fragment else '')
  return relative(cur,dst)+('#'+u.fragment if u.fragment else '')
 tree=trees[(c['w'],ref)]
 if path in tree or (path.endswith('/') and any(x.startswith(path) for x in tree)):
  dst=evidence(c,ref,path);return relative(cur,dst)+('#'+u.fragment if u.fragment else '')
 # A stale link in source cannot silently become a broken local route.
 link_notes.append((cur,path,'unmapped original source link'));return c['url']+'/blob/'+ref+'/'+path+('#'+u.fragment if u.fragment else '')
def render(s,c,ref,name,cur,lang,statement=False):
 tokens=md.parse(protect(s));n=0
 def walk(ts):
  nonlocal n
  for i,t in enumerate(ts):
   if t.type=='link_open':t.attrSet('href',resolve(c,ref,name,cur,t.attrGet('href'),lang))
   elif t.type=='heading_open':
    if statement and t.tag=='h3':n+=1;t.attrSet('id','result-'+str(n))
    elif i+1<len(ts):t.attrSet('id',re.sub(r'[^\w\- ]','',ts[i+1].content.lower()).replace(' ','-'))
   if t.children:walk(t.children)
 walk(tokens)
 result=md.renderer.render(tokens,md.options,{})
 return result.replace('<table>','<div class="table-scroll" tabindex="0"><table>').replace('</table>','</table></div>'),n
titles={};reader={}
for slug,c in C.items():
 titles[slug]={}
 for lang in work_langs(slug):
  if c['w']=='M7':titles[slug][lang]=L[lang]['m7title'];continue
  name=c['reader'].format(lang);s=text(c,c['ref'],name)
  if c.get('english_only'):s=s.replace('\r\n','\n')
  assert s.startswith('# ');titles[slug][lang]=s.splitlines()[0][2:].strip()
  headings=list(re.finditer(r'^## (.+)$',s,re.M));assert (len(headings)>=2 if c.get('english_only') else len(headings)==2),(slug,lang)
  if c.get('english_only'):assert [m[1].strip() for m in headings[:2]]==['Abstract','Main results']
  abstract=s[headings[0].end():headings[1].start()].strip()
  # Only duplicate navigation lines; scientific definitions and paragraphs retained.
  abstract='\n'.join(x for x in abstract.splitlines() if not (x.lstrip().startswith(('[','- [')) and (re.search(r'README\.[^.]+\.md',x) or '.pdf)' in x or 'FORMAL-STATEMENT-INDEX' in x or '/releases/tag/' in x or 'PUBLIC-CITATION-INDEX.md)' in x)))
  if c['w']=='M10':
   # These literal ASCII expressions in all six canonical abstracts have the
   # same mathematical meaning; only the HTML presentation is typeset.
   mapping=[('beta(A) <= ceil(3n/2)',r'$\beta(A)\le\lceil 3n/2\rceil$'),('beta(n,3)',r'$\beta(n,3)$'),('beta(A)',r'$\beta(A)$'),('ceil(4n/3)',r'$\lceil4n/3\rceil$'),('n >= 6',r'$n\ge6$'),('F_3',r'$F_3$')]
   for old,new in mapping:assert old in abstract,(slug,lang,old)
   lookup=dict(mapping)
   abstract=re.sub('|'.join(re.escape(old) for old,new in mapping),lambda m:lookup[m[0]],abstract)
  reader[(slug,lang)]=(name,'' if c.get('english_only') else abstract,s[headings[1].end():headings[2].start() if c.get('english_only') and len(headings)>2 else len(s)].strip())
for slug,c in C.items():
 c['scholarly']=scholarly.load(c,text)
 if c.get('registration'):assert c['registration']['title']==titles[slug]['en'],(slug,'registered title mismatch')
c=C['identifying-codes'];m7=next(v for v in H['identifying-codes'] if v['tag']==c['tag']);pdf=(D/'identifying-codes/paper.pdf').read_bytes() if (D/'identifying-codes/paper.pdf').is_file() else (V/'M7/paper.pdf').read_bytes()
asset=next(x for x in m7['assets'] if x['name']=='paper.pdf');assert asset['digest']=='sha256:'+sha(pdf)
put(D/'identifying-codes/paper.pdf',pdf)
for slug,c in C.items():
 current=next(v for v in H[slug] if v['tag']==c['tag'])
 c['assets']=[{'name':a['name'],'size':a['size'],'sha256':a['digest'].split(':')[1]} for a in current['assets']]
 expected=next(row['current_publication']['assets'] for row in catalogue['projects'] if row['id']==c['repo']);assert {a['name']:(a['size'],a['sha256']) for a in expected}=={a['name']:(a['size'],a['sha256']) for a in c['assets']}
 for version in H[slug]:
  if version['tag']==c['tag']:continue
  for a in version['assets']:
   if a['name'].endswith('.pdf'):
    p=D/slug/'history'/version['tag']/a['name'];raw=p.read_bytes();assert len(raw)==a['size'] and 'sha256:'+sha(raw)==a['digest']
 for a in c['assets']:
  if a['name'].endswith('.pdf'):assert sha((D/slug/a['name']).read_bytes())==a['sha256']
 c['page_counts']={n:len(PdfReader(D/slug/n).pages) for n in c['pdfs'].values()}
 title=titles[slug]['en'];key='bakhodirkhodzhaev2026'+slug.replace('-','')
 bib='@misc{'+key+',\n  author = {Bakhodirkhodzhaev, Timur},\n  title = {'+title+'},\n  year = {2026},\n  howpublished = {Preprint},\n  note = {Version '+c['version']+'; manuscript dated '+c['first']+('; revised '+c['rev'] if c['rev']!=c['first'] else '')+'},\n'+('  doi = {'+c['registration']['doi']+'},\n' if c.get('registration') else '')+'  url = {'+(c['registration']['doi_url'] if c.get('registration') else c['release'])+'}\n}\n'
 write(D/slug/'citation.bib',bib);c['bib']=bib

for c in C.values():c['discovery']=discovery.prepare(c,site,author,ORCID,work_langs(c['slug']),reader,titles,L,route,get,write,put,D,inputs)

PAGE_UNIT={'en':'pp.','ru':'стр.','es':'págs.','ja':'ページ','zh-Hans':'页','zh-Hant':'頁'}
FULL_VIEW={'en':'Continuous reading','ru':'Непрерывное чтение','es':'Lectura continua','ja':'通読','zh-Hans':'连续阅读','zh-Hant':'連續閱讀'}
def file_items(c,lang,cur):
 t=L[lang];rows=[];assets={a['name']:a for a in c['assets']};names=list(c['pdfs'].values())
 if lang=='ru':names.sort(key=lambda x:('.ru.' not in x,'Supplement' in x))
 for n in names:
  label=(t['supp'] if n.startswith('Supplement') else t['paper'])+' · '+(t['russian'] if '.ru.' in n else t['english'])
  if lang=='ru':label=(t['supp'] if n.startswith('Supplement') else t['paper'])+(' на русском' if '.ru.' in n else ' на английском')
  if lang=='en':label=('Russian ' if '.ru.' in n else 'English ')+('supplement' if n.startswith('Supplement') else 'article')
  pages=c['page_counts'][n]
  rows.append('<li>'+link(cur,pdf_link(c,n),label,' class="pdf-link"')+'<small>PDF · '+str(pages)+' '+PAGE_UNIT[lang]+' · '+link(cur,pdf_link(c,n),t['download'],' download')+'</small></li>')
 return '<ul class="file-list">'+''.join(rows)+'</ul>'
def m7_table(t):
 vals=[('11/30','11/30'),('3183418181817/10000000000000','9/28'),('3560438128069/8276688000000','45/104'),('41094989009/98155651209','53/126')]
 return '<div class="table-scroll" tabindex="0"><table><thead><tr>'+''.join('<th>'+E(t[x])+'</th>' for x in ('grid','lower','upper'))+'</tr></thead><tbody>'+''.join('<tr id="result-'+str(i+1)+'"><th>'+E(t['grids'][i])+'</th><td>'+a+'</td><td>'+b+'</td></tr>' for i,(a,b) in enumerate(vals))+'</tbody></table></div>'
def paper(lang,slug,c):
 t=L[lang];extra=EXTRA[lang];cur=route(lang,slug);i=list(C).index(slug);title=titles[slug][lang]
 out=header(cur,lang,title,slug,True)+'<div class="breadcrumb">'+link(cur,route(lang),t['all'])+'</div>'
 out+='<article class="manuscript"><header class="paper-header"><p class="discipline">'+E(c['discipline'] if c.get('english_only') else t['discipline'][i])+'</p><h1>'+E(title)+'</h1><p class="byline"><a href="https://orcid.org/0009-0009-0068-8582">'+E(author_display(lang))+'</a></p><p class="edition">'+E(t['first'])+' '+date(c['first'],lang)+(' · '+E(t['revised'])+' '+date(c['rev'],lang) if c['rev']!=c['first'] else '')+'</p>'+('<p class="article-doi"><span>'+E(READING[lang][3])+'</span> '+link(cur,c['registration']['doi_url'] if c.get('registration') else '#citation',c['doi'])+'</p>' if c.get('doi') else '')+'</header>'
 nav=[('abstract','abstract'),('results','results'),('verification','verification'),('materials','materials'),('citation','cite'),('history','history')]
 out+='<nav class="article-nav" aria-label="'+E(t['details'])+'">'+''.join(link(cur,'#'+k,t[l]) for k,l in nav)+link(cur,'#all',MODE_LABELS[lang][0],' class="all-sections" data-full-label="'+E(MODE_LABELS[lang][0])+'" data-compact-label="'+E(MODE_LABELS[lang][1])+'"')+'</nav><div class="paper-layout" id="all"><div class="paper-text">'
 if c['w']=='M7':
  ab='<p>'+E(t['m7'])+'</p><p>'+E(t['m7note'])+'</p>';res=m7_table(t)+'<p>'+E(t['m7scope'])+'</p>';n=4;name='README.md'
 else:
  name,abstract,statements=reader[(slug,lang)]
  abstract=scholarly.remaining_reader_context(abstract,c['scholarly']['abstracts'].get(lang))
  ab,_=render(abstract,c,c['ref'],name,cur,lang);res,n=render(statements,c,c['ref'],name,cur,lang,True)
  assert n==c.get('statement_count',12 if c['w']=='M10' else 11)
 if c['w']!='M7':res=compact_results(res,n,lang)
 original=c['scholarly']['abstracts'].get(lang)
 if original:
  original_html,_=render(original,c,c['ref'],scholarly.SOURCE[c['w']][lang],cur,lang)
  ab='<div class="manuscript-abstract">'+original_html+'</div>'+('<details class="reader-guide"><summary>'+E(scholarly.LABELS[lang][1])+'</summary>'+ab+'</details>' if ab.strip() else '')
 out+=section('abstract',t['abstract'] if original else scholarly.LABELS[lang][6],ab)+section('results',t['results'],res)
 reader_stats.append({'page':cur,'statements':n,'source':name})
 docs=[(evidence(c,c['ref'],name),label) for name,label in c['evidence_docs']] if c.get('english_only') else [(evidence(c,c['ref'],name),t['proofs'][k]) for name,k in c['docs']]
 related=c['related'] if c.get('english_only') else [ [('https://mathoverflow.net/a/499014','Myerson'),('https://doi.org/10.2307/2589146','Leep–Myerson (1999)'),('https://github.com/MstfOztrk/semimagic-permutation-length/blob/a954850fea6d870bb708b9d26279303ad5613295/paper/semimagic-permutation-length-en.pdf','Öztürk (2026)')], [('https://oeis.org/A291775','OEIS A291775'),('https://github.com/lefttosolve2/open-math-agents/pull/77207','Left to Solve'),('https://isitsolved.com/journal/2611.00403/the-domination-number-of-the-finite-sierpinski-carpet-graph','IIS:2611.00403')], [('https://arxiv.org/abs/2610.32192v4','Sampaio'),('https://doi.org/10.5281/zenodo.24136377','Tsujimura'),('https://doi.org/10.3233/FI-242186','Salo–Törmä')] ][i]
 out+=section('verification',t['verification'],'<p>'+E(c['evidence_text'] if c.get('english_only') else t['evidence'][i])+'</p><p class="source-note">'+E(t['original'])+'</p>'+listlinks(cur,docs)+'<h3>'+E(extra['related'])+'</h3><p>'+E(c['related_text'] if c.get('english_only') else extra['relatedText'][i])+'</p><p class="resource-links">'+' · '.join(link(cur,u,l) for u,l in related)+'</p><p>'+E(c['ai_text'] if c.get('english_only') else extra['ai'][i])+'</p>')
 files=file_items(c,lang,cur);downloads=[]
 for a in c['assets']:
  if a['name'].endswith('.pdf'):continue
  label=(t['proof'] if 'Proof-Exports' in a['name'] or 'supplement-public' in a['name'] else t['source'] if a['name'].endswith('.zip') else a['name'])
  u=c['url']+'/releases/download/'+c['tag']+'/'+a['name']
  downloads.append('<li>'+link(cur,u,label+' · '+a['name'])+'<small>'+str(round(a['size']/1024))+' KB · SHA-256 <code>'+a['sha256']+'</code></small></li>')
 out+=section('materials',t['materials'],'<p>'+E(c['pdf_note'] if c.get('english_only') else t['m7note'] if c['w']=='M7' else t['pdfnote'])+'</p>'+files+'<h3>'+E(t['download'])+'</h3><p class="source-note">'+E(extra['archives'])+'</p><ul class="material-list">'+''.join(downloads)+'</ul><p class="resource-links">'+link(cur,c['url'],t['repository'])+' · '+link(cur,c['release'],t['release'])+' · '+link(cur,'#rights',t['rights'])+'</p><h3>'+E(discovery.LABELS[lang][0])+'</h3>'+listlinks(cur,[(slug+'/'+discovery.reader_name(lang),discovery.LABELS[lang][1]+' · Markdown'),(slug+'/metadata.jsonld',discovery.LABELS[lang][3]+' · JSON-LD'),(slug+'/statements.json',t['results']+' · JSON'),(slug+'/linkset.json','Linkset · JSON')]+[(a['url'].removeprefix(site),discovery.LABELS[lang][2]+' · '+a['language']+' · '+a['url'].split('/')[-1]) for a in c['discovery']['assets'] if a['role'].endswith('_source')]))
 orig=[(evidence(c,c['ref'],'CITATION.cff'),t['proofs'][6])]
 if c['w']=='M10':orig.append((evidence(c,c['ref'],'CITATION.bib'),t['proofs'][7]))
 out+=section('citation',t['cite'],'<p>'+E(author+'. '+titles[slug]['en']+'. '+c['version']+' (2026).')+'</p>'+('<p class="source-note">'+E(t['bibnote'])+' '+link(cur,c['registration']['doi_url'],c['registration']['doi'])+' · '+link(cur,'https://doi.org/'+c['registration']['concept_doi'],t['conceptdoi'])+'</p>' if c.get('registration') else '')+'<div class="citation-box"><div class="citation-actions"><span>BibTeX</span><button type="button" class="copy-bib" data-copied="'+E(t['copied'])+'" data-fail="'+E(t['fail'])+'">'+E(t['copy'])+'</button>'+link(cur,slug+'/citation.bib',t['download'],' download')+'</div><pre><code id="bibtex">'+E(c['bib'])+'</code></pre><span class="copy-status" role="status"></span></div>'+listlinks(cur,orig)+scholarly.citation_markup(c['scholarly'],lang,link,cur))
 hist='<p>'+E(c['change_text'] if c.get('english_only') else extra['changes'][i])+'</p><div class="version-list">'
 for version in H[slug]:
  tag=version['tag'];current=tag==c['tag'];title=extra['current'] if current else extra['previous'];hist+='<details'+(' open' if current else '')+'><summary><strong>'+E(title)+' · '+E(tag)+'</strong> '+date(version['published_at'][:10],lang)+'</summary><ul class="resource-list">'
  for a in version['assets']:
   u=(slug+'/'+a['name'] if current else slug+'/history/'+tag+'/'+a['name']) if a['name'].endswith('.pdf') else a['url']
   hist+='<li>'+link(cur,u,a['name'])+' <small>'+str(round(a['size']/1024))+' KB</small></li>'
  hist+='</ul><p class="resource-links">'+link(cur,version['url'],t['release'])+'</p></details>'
 hist+='</div>'
 out+=section('history',t['history'],hist)
 license_names=['LICENSE','LICENSING.md','THIRD-PARTY-NOTICES.md'] if c.get('english_only') else ['LICENSE','LICENSE-CC-BY-4.0.txt','NOTICE.md'] if c['w']=='M7' else ['LICENSE','LICENSE-ARTICLE.txt','THIRD-PARTY-NOTICES.md']
 lic=[(evidence(c,c['ref'],name),t['proofs'][8+j]) for j,name in enumerate(license_names) if name in trees[(c['w'],c['ref'])]]
 out+=section('rights',t['rights'],'<p>'+E(c['rights_text'] if c.get('english_only') else extra['rightsText'][i])+'</p>'+listlinks(cur,lic)+'<p class="resource-links">'+link(cur,'#materials',t['materials'])+'</p>')+'</div><aside class="paper-aside" aria-label="'+E(t['details'])+'"><div class="aside-block"><h2>'+E(t['read'])+'</h2>'+files+'</div><div class="aside-block"><h2>'+E(t['details'])+'</h2><dl><dt>'+E(t['version'])+'</dt><dd>'+E(c['version'])+'</dd>'+('<dt>MSC 2020</dt><dd>'+('05B20 · 15B33 · 15B36' if c['w']=='M10' else '05C69 · 05C30 · 05C85')+'</dd>' if c['w'] in ('M10','M11') else ('<dt>MSC 2020</dt><dd>'+E(' · '.join(c['msc']))+'</dd>' if c.get('english_only') else ''))+'</dl><p class="source-note">'+E(t['type'])+'</p></div><div class="aside-block"><h2>'+E(t['materials'])+'</h2>'+listlinks(cur,[('#verification',t['verification']),('#citation',t['cite']),('#materials',t['download']),('#history',t['history'])])+'</div></aside></div></article>'+footer(lang)
 return out
for lang,t in L.items():
 cur=route(lang);out=header(cur,lang,t['home'])+'<header class="home-intro"><h1>'+E(t['home'])+'</h1><p>'+E(t['intro'])+'</p></header><section class="works" aria-labelledby="works"><h2 id="works">'+E(t['papers'])+' <span>2026</span></h2><ol class="paper-list">'
 # New research first; keep original locale-array indices and stable ties.
 for i,(slug,c) in sorted(enumerate(C.items()),key=lambda row:row[1][1]['public'],reverse=True):
  target_lang=lang if lang in work_langs(slug) else 'en'
  pdf='paper.pdf' if c['w']=='M7' else 'Article.ru.pdf' if target_lang=='ru' else 'Article.en.pdf'
  out+='<li data-work="'+slug+'"><div class="paper-date">'+date(c['public'],lang,True)+('<small>'+E(t['revised'])+' '+date(c['rev'],lang,True)+'</small>' if c['rev']!=c['first'] else '')+'</div><div><p class="discipline">'+E(c['discipline'] if c.get('english_only') else t['discipline'][i])+'</p><h3>'+link(cur,route(target_lang,slug),titles[slug][target_lang]+(' · EN' if target_lang!=lang else ''))+'</h3><p class="summary">'+E(c['summary'] if c.get('english_only') else t[c['w'].lower()])+'</p><div class="paper-links">'+link(cur,route(target_lang,slug),t['abstract'])+' '+link(cur,route(target_lang,slug)+'#results',t['results'])+' '+link(cur,pdf_link(c,pdf),'PDF · '+('RU' if '.ru.' in pdf else 'EN'))+' '+link(cur,route(target_lang,slug)+'#verification',t['verification'])+'</div></div></li>'
 out+='</ol></section><p class="catalogue-note">'+E(t['scope'])+'</p><p class="resource-links">'+link(cur,'atom.xml',scholarly.LABELS[lang][4])+' · '+link(cur,'research-index.json',scholarly.LABELS[lang][5])+' · '+link(cur,'llms.txt','LLMs.txt')+'</p>'+footer(lang)
 generated[cur]=out
 for slug,c in C.items():
  if lang in work_langs(slug):generated[route(lang,slug)]=paper(lang,slug,c)
done=set()
while True:
 jobs=[(path,job) for path,job in pending.items() if path not in done]
 if not jobs:break
 for cur,(c,ref,n) in jobs:
  done.add(cur);w=c['w'];title=n.rstrip('/').split('/')[-1];raw=None
  if n.endswith('/'):
   children=sorted(x for x in trees[(w,ref)] if x.startswith(n) and not x.endswith(('.zip','.olean')))
   body=listlinks(cur,[(evidence(c,ref,x),x.removeprefix(n)) for x in children])
  else:
   raw=get(c,ref,n);rawpath=c['slug']+'/evidence/raw/'+ref[:12]+'/'+n
   put(D/rawpath,raw)
   if n.endswith('.md'):
    s=raw.decode('utf-8-sig')
    if s.startswith('# '):title=s.splitlines()[0][2:].strip();s=s.split('\n',1)[1]
    body,_=render(s,c,ref,n,cur,'en')
   else:
    try:s=raw.decode('utf-8-sig')
    except UnicodeDecodeError:s=None
    if s is None:body='<p>Binary source artifact. '+link(cur,rawpath,'Download exact file',' download')+'</p>'
    else:body='<pre class="source-code"><code>'+''.join('<span class="code-line" id="L'+str(i)+'"><a href="#L'+str(i)+'" class="line-no" aria-label="Line '+str(i)+'">'+str(i)+'</a><span>'+E(l)+'</span></span>\n' for i,l in enumerate(s.splitlines(),1))+'</code></pre>'
   body='<p class="source-note">Original English source · <code>'+E(ref[:12])+'</code> · '+link(cur,rawpath,'Download original',' download')+'</p>'+body
  backmap={l:{'href':relative(cur,route(l,c['slug'])),'label':EXTRA[l]['back']} for l in work_langs(c['slug'])}
  generated[cur]=header(cur,'en',title,c['slug'],locales=False)+'<div class="breadcrumb">'+link(cur,route('en',c['slug'])+'#verification','Back to paper · Verification',' data-portal-back="'+E(json.dumps(backmap,ensure_ascii=False))+'"')+'</div><article class="evidence-page"><h1>'+E(title)+'</h1><p class="source-note">'+E(n)+' · Git blob snapshot '+E(ref[:12])+'</p>'+body+'<p class="source-note">'+link(cur,c['url']+('/tree/' if n.endswith('/') else '/blob/')+ref+'/'+n.rstrip('/'),'Original technical repository')+'</p></article>'+footer('en')
  assert len(done)<300, 'unexpected evidence graph growth'
print('Generated page templates',len(generated),'source viewers',len(done),'math expressions',len(math),flush=True)
katex=V/'package/dist/katex.js'
js='const k=require(process.argv[1]);let s="";process.stdin.setEncoding("utf8");process.stdin.on("data",x=>s+=x);process.stdin.on("end",()=>{const out=JSON.parse(s).map(x=>{try{return {key:x.key,html:k.renderToString(x.tex,{displayMode:x.display,throwOnError:true,trust:false,strict:"ignore",output:"htmlAndMathml",maxExpand:1000})}}catch(e){return {key:x.key,error:String(e),tex:x.tex}}});console.log(JSON.stringify(out));});'
r=subprocess.run(['node','-e',js,str(katex)],input=json.dumps(math,ensure_ascii=False).encode('utf8'),capture_output=True,timeout=60,check=True)
results=json.loads(r.stdout);errors=[x for x in results if 'error' in x]
write(V/'math-render-errors.json',json.dumps(errors,ensure_ascii=False,indent=2))
if errors:raise ValueError(('KaTeX errors',len(errors),errors[:4]))
replacement={x['key']:x['html'] for x in results}
for cur,s in generated.items():
 s=re.sub(r'PORTALMATH\d{7}TOKEN',lambda m:replacement[m[0]],s)
 assert 'PORTALMATH' not in s
 write(D/cur,s)
v=D/'vendor/katex';v.mkdir(parents=True,exist_ok=True)
shutil.copy2(V/'package/dist/katex.min.css',v/'katex.min.css')
shutil.copytree(V/'package/dist/fonts',v/'fonts',dirs_exist_ok=True)
shutil.copy2(V/'package/LICENSE',v/'LICENSE')
# Fail generation on a broken PDF path or a physical page outside the exact PDF.
from html.parser import HTMLParser
class PDFLinks(HTMLParser):
 def __init__(self):super().__init__();self.links=[]
 def handle_starttag(self,tag,attrs):
  if tag=='a':
   u=dict(attrs).get('href')
   if u:self.links.append(u)
pdf_counts={p.relative_to(D).as_posix():len(PdfReader(p).pages) for p in D.rglob('*.pdf')}
pdf_refs=pdf_fragments=0
for cur in generated:
 parser=PDFLinks();parser.feed((D/cur).read_text(encoding='utf8'))
 for url in parser.links:
  u=urllib.parse.urlsplit(url)
  if u.scheme or not u.path.lower().endswith('.pdf'):continue
  name=posixpath.normpath(posixpath.join(posixpath.dirname(cur),urllib.parse.unquote(u.path)))
  assert name in pdf_counts,(cur,url,'missing PDF')
  pdf_refs+=1
  if u.fragment.startswith('page='):
   q=int(u.fragment[5:]);assert 1<=q<=pdf_counts[name],(cur,url,pdf_counts[name])
   pdf_fragments+=1
print('PDF references',pdf_refs,'physical page anchors',pdf_fragments,'all valid',flush=True)
# Discovery artifacts are local only; explicit release indexing profile affects primary pages.
from xml.etree import ElementTree as ET
ns='http://www.sitemaps.org/schemas/sitemap/0.9'; xhtml='http://www.w3.org/1999/xhtml'
ET.register_namespace('',ns);ET.register_namespace('xhtml',xhtml)
urlset=ET.Element('{'+ns+'}urlset')
for lang in langs:
 for slug in ['',*C]:
  if lang not in work_langs(slug):continue
  cur=route(lang,slug);assert cur in generated
  item=ET.SubElement(urlset,'{'+ns+'}url')
  ET.SubElement(item,'{'+ns+'}loc').text=puburl(cur)
  # Explicit reviewed date of substantive discovery-layer update, not rebuild time.
  ET.SubElement(item,'{'+ns+'}lastmod').text='2026-12-09'
  for alternate in [*work_langs(slug),'x-default']:
   ET.SubElement(item,'{'+xhtml+'}link',{'rel':'alternate','hreflang':alternate,'href':puburl(route('en' if alternate=='x-default' else alternate,slug))})
ET.indent(urlset,space='  ')
put(D/'sitemap.xml',ET.tostring(urlset,encoding='utf-8',xml_declaration=True)+b'\n')
write(D/'404.html',(G/'tools/portal-404.html').read_text(encoding='utf8'))
scholarly.artifacts(D,C,H,titles,site,author,ORCID,langs,route,write,put)
write(G/'portal-build-manifest.json',json.dumps({'schema':'academic-portal/1','sources':inputs,'reader_pages':reader_stats,'generated_pages':sorted(generated),'math_count':len(math),'formula_render_errors':0,'pdf_pages':pdf_counts,'pdf_references':pdf_refs,'pdf_page_anchors':pdf_fragments,'unmapped_source_links':link_notes,'renderer':{'markdown_it':'4.0.0','katex':'0.16.22'},'discovery':{'sitemap_urls':len(urlset),'error_page':'404.html','indexing':indexing},'publication':'local_candidate'},ensure_ascii=False,indent=2)+'\n')
# The root README table is a projection of the same version identity, not a
# fourth manually maintained catalogue. Validate the real generated consumer.
site_index=rd(D/'research-index.json')
write(G/'assets/research-overview.svg',integrity.overview_svg(site_index))
for name,table in [('README.md',integrity.catalogue_table(catalogue,site_index)),('RESEARCH-INDEX.md',integrity.reference_table(catalogue,site_index))]:
 text=integrity.replace_table((G/name).read_text(encoding='utf8'),table)
 if name=='README.md':text=integrity.replace_block(text,'current-summaries',integrity.repository_summaries(site_index))
 write(G/name,text)
print('CROSS-SURFACE',json.dumps(integrity.run(G)),flush=True)
print('BUILT',len(generated),'HTML pages;',len(math),'formulas; exact PDFs',flush=True)

