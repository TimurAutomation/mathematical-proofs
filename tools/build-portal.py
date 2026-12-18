from pathlib import Path, PurePosixPath
import argparse, base64, hashlib, html, json, posixpath, re, shutil, subprocess, urllib.parse, urllib.request, time
from markdown_it import MarkdownIt
from pypdf import PdfReader
import importlib
scholarly=importlib.import_module('portal-scholarly')
discovery=importlib.import_module('portal-discovery')
integrity=importlib.import_module('portal-integrity')
live=importlib.import_module('portal-live')
source=importlib.import_module('portal-source')
catalogue_ui=importlib.import_module('portal-catalogue')
ORCID='0009-0009-0068-8582'

G=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser()
parser.add_argument('--inputs',type=Path,default=G.parent.parent/'portal-build-vendor')
parser.add_argument('--source-root',type=Path,default=G.parent)
network=parser.add_mutually_exclusive_group()
network.add_argument('--offline',action='store_true',help='fail on missing immutable local source')
network.add_argument('--hydrate',action='store_true',help='hydrate immutable public Git sources by exact SHA; no deployment')
parser.add_argument('--indexing-profile',choices=('preview','release'),default='preview',help='local build only; release permits indexing of primary pages, never deploys')
parser.add_argument('--notes-drafts',type=Path,help='private local note file outside this site repository, preview only')
parser.add_argument('--research-progress',type=Path,help='private research status snapshot; preview only, outside site repository')
parser.add_argument('--research-source-root',type=Path,help='private mathematical source root for exact evidence pin validation')
args=parser.parse_args(); V=args.inputs.resolve(); SRC=args.source_root.resolve(); D=G/'docs'
if args.indexing_profile=='release' and not (args.offline or args.hydrate):parser.error('release requires --offline or --hydrate')
if args.indexing_profile=='release' and (args.research_progress or args.notes_drafts or args.research_source_root):parser.error('private inputs forbidden in release')
C=source.materialize(G)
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
 for attempt in range(3):
  try:return json.loads(subprocess.check_output(['gh','api',endpoint],timeout=60))
  except (subprocess.TimeoutExpired,subprocess.CalledProcessError):
   if attempt==2:raise
   time.sleep(2**attempt)
L=rd(G/'tools/portal-locales.json'); langs=list(L); native={'en':'English','ru':'Русский','es':'Español','ja':'日本語','zh-Hans':'简体中文','zh-Hant':'繁體中文'}
author='Timur Bakhodirkhodzhaev'; brand='Timur Automation'; author_ru='Тимур Баходирходжаев'; site='https://timurautomation.github.io/mathematical-proofs/'
H=rd(G/'tools/portal-release-history.json'); EXTRA=rd(G/'tools/portal-context.json'); catalogue=rd(G/'research-index.json')
for slug,c in C.items():
 if c.get('english_only'):
  assert c['languages']==['en']
  scholarly.SOURCE[c['w']]={'en':c['manuscript_source']};scholarly.MSC[c['w']]=c['msc']
 elif c.get('reader_format')=='theorem-markdown':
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
def tree_for(c,ref,legacy):
 assert re.fullmatch(r'[0-9a-f]{40}',ref),('not immutable',ref)
 w=c['w'];p=V/'trees'/(w+'-'+ref+'.json')
 candidates=[p,*[V/name for name in legacy]]
 for q in candidates:
  if q.is_file():
   j=rd(q)
   if j['ref']==ref:
    if q!=p:write(p,json.dumps(j))
    return j['blobs']
 x=gh('repos/TimurAutomation/'+c['repo']+'/git/trees/'+ref+'?recursive=1')
 assert not x['truncated']
 j={'ref':ref,'blobs':{e['path']:e['sha'] for e in x['tree'] if e['type']=='blob'}}
 write(p,json.dumps(j));return j['blobs']
for c in C.values():
 w=c['w'];ref=c['ref']
 refs={ref:[w+'-tree.json'] if c.get('english_only') or w=='M7' else [w+'-current-tree.json']}
 if c.get('oldref'):refs.setdefault(c['oldref'],[]).append(w+'-tree.json')
 for historic_ref,names in c.get('historical_sources',{}).items():refs.setdefault(historic_ref,[]).append(w+'-'+historic_ref[:12]+'-tree.json')
 for ref,legacy in refs.items():trees[(w,ref)]=tree_for(c,ref,legacy)
 for ref,names in c.get('historical_sources',{}).items():
  j=trees[(w,ref)];assert all(n in j or (n.endswith('/') and any(k.startswith(n) for k in j)) for n in names)
def get(c,ref,name):
 k=(c['w'],ref,name)
 if k in sources:return sources[k]
 expected=trees[(c['w'],ref)][name];p=V/'blobs'/expected;raw=None
 if p.is_file():raw=p.read_bytes()
 elif (D/c['slug']/'evidence/raw'/ref[:12]/name).is_file() and blobsha((D/c['slug']/'evidence/raw'/ref[:12]/name).read_bytes())==expected:raw=(D/c['slug']/'evidence/raw'/ref[:12]/name).read_bytes()
 elif c.get('english_only') and (V/'exact-source'/c['w']/name).is_file():raw=(V/'exact-source'/c['w']/name).read_bytes()
 elif c['w']=='M7' and (V/'M7'/name).is_file():raw=(V/'M7'/name).read_bytes()
 elif c['w']!='M7':
  q=SRC/c['w']/name
  if q.is_file() and blobsha(q.read_bytes())==expected:raw=q.read_bytes()
  else:
   r=subprocess.run(['git','-C',str(SRC/c['w']),'show','HEAD:'+name],capture_output=True,timeout=10)
   if r.returncode==0 and blobsha(r.stdout)==expected:raw=r.stdout
 if raw is None or blobsha(raw)!=expected:
  if args.offline:raise RuntimeError('Missing exact cached source: '+c['repo']+'/'+ref+'/'+name)
  url='https://raw.githubusercontent.com/TimurAutomation/'+c['repo']+'/'+ref+'/'+urllib.parse.quote(name,safe='/')
  for attempt in range(3):
   try:
    with urllib.request.urlopen(url,timeout=45) as response:
     assert urllib.parse.urlsplit(response.geturl()).hostname=='raw.githubusercontent.com'
     raw=response.read()
    if blobsha(raw)==expected:break
   except OSError:
    if attempt<2:time.sleep(2**attempt)
  if raw is None or blobsha(raw)!=expected:
   j=gh('repos/TimurAutomation/'+c['repo']+'/git/blobs/'+expected)
   raw=base64.b64decode(j['content']);assert j['sha']==expected
 assert blobsha(raw)==expected,(c['w'],ref,name)
 if not p.exists() or blobsha(p.read_bytes())!=expected:put(p,raw)
 sources[k]=raw;inputs['/'.join(k)]={'git_blob':expected,'sha256':sha(raw),'bytes':len(raw)}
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
 pat=r'<h3 id="result-(\d+)">(.*?)</h3>'
 headings=list(re.finditer(pat,s,re.S))
 assert len(headings)==n and [int(m[1]) for m in headings]==list(range(1,n+1))
 prefix=s[:headings[0].start()]
 parts=[]
 for i,m in enumerate(headings):
  old=re.fullmatch(r'(\d+)\.\s*(.*)',m[2],re.S)
  if old:
   assert m[1]==old[1];title=old[2]
  else:
   assert re.fullmatch(r'(?:Theorem|Corollary|Lemma|Proposition) \d+ — .+',m[2],re.S)
   title=m[2]
  body=s[m.end():headings[i+1].start() if i+1<n else len(s)]
  parts.append(f'<details class="result-entry" id="result-{m[1]}"'+f'><summary><h3><span class="result-number">{m[1]}</span><span class="result-title">{title}</span></h3></summary><div class="result-body">'+body+'</div></details>')
 expand,collapse,label,*_=READING[lang]
 controls=f'<div class="result-toolbar"><span>{n} · {E(label)}</span><div><button type="button" data-results="open">{E(expand)}</button><button type="button" data-results="close">{E(collapse)}</button></div></div>'
 return prefix+controls+'<div class="result-list">'+''.join(parts)+'</div>'

MODE_LABELS={'en':('Read in full','By section','Switch color theme'),'ru':('Читать целиком','По разделам','Переключить тему'),'es':('Leer completo','Por sección','Cambiar tema'),'ja':('通読','セクション別','配色を切り替える'),'zh-Hans':('阅读全文','按章节','切换主题'),'zh-Hant':('閱讀全文','按章節','切換主題')}
READ_UI=rd(G/'tools/portal-reading-labels.json')
RESEARCH_STATUS=rd(G/'tools/portal-research-status.json')
NOTES=rd(G/'tools/portal-notes.json')
LIVE=live.load(NOTES.get('research',[]),args.research_progress,root=args.research_source_root,site_root=G,preview=indexing=='preview_noindex')
PROGRESS={rows[-1]['topic']:rows for rows in LIVE if rows[-1].get('topic')}
assert len(PROGRESS)==sum(bool(rows[-1].get('topic')) for rows in LIVE)
for rows in LIVE:
 assert not rows[-1].get('article') or rows[-1]['article'] in C
assert NOTES.get('schema')=='research-notes/v1'
assert all(n.get('visibility')=='published' for n in NOTES['notes']), 'private drafts must not enter the tracked site data'
if args.notes_drafts:
 assert indexing=='preview_noindex','draft input is forbidden in release builds'
 private=args.notes_drafts.resolve()
 assert not private.is_relative_to(G.resolve()),'draft input must stay outside the site repository'
 draft_notes=rd(private)
 assert draft_notes.get('schema')=='research-notes/v1'
 assert all(n.get('visibility')=='draft' for n in draft_notes['notes'])
 NOTES={'schema':'research-notes/v1','notes':NOTES['notes']+draft_notes['notes']}
TOPIC_SPEC=rd(G/'tools/portal-topics.json')
def historical_note_result(result,config,history,work):
 # The note pins a scientific version. Its native DOI version can differ from
 # the GitHub tag, but both must resolve to the same exact historical source.
 commit=result['commit'];version=result['version']
 if commit not in config.get('historical_sources',{}):return False
 if any(row['tag'].lstrip('vV')==version.lstrip('vV') for row in history):return True
 previous=work.get('previous_publications',[])
 for row in history:
  reg=row.get('registration') or {}
  if reg.get('version')!=version or not reg.get('doi'):continue
  if any(w.get('source_commit')==commit and w.get('version')==version and w.get('release_tag')==row['tag'] and w.get('doi')==reg['doi'] for w in previous):return True
 return False
for rows in LIVE:
 e=rows[-1]
 if e.get('topic'):assert e['topic'] in {r['slug'] for r in TOPIC_SPEC.get(e.get('article'),[])}, 'unknown research topic'
 if e.get('publication_result'):
  pr=e['publication_result'];c=C[e['article']]
  # Historical result pins remain valid as historical claims; a new article release must not wait for editorial review.
  e['publication_result_current']=pr['commit']==c['ref'] and pr['version']==c['version']
  historical_catalogue=next(row for row in catalogue['projects'] if row['id']==c['repo'])
  assert e['publication_result_current'] or historical_note_result(pr,c,H[e['article']],historical_catalogue), ('unresolved published result identity',e['id'])
 if e.get('release_delta'):
  d=e['release_delta'];c=C[e['article']]
  assert (d['baseline_commit']==c['ref'] and d['baseline_version']==c['version']) or d['baseline_commit'] in c.get('historical_sources',{}),('review update against actual public statement',e['id'])
# Published statement entries are retained in the source history, never listed
# as new work. Independent unpublished descendants are not lost.
ALL_LIVE=LIVE
LIVE=live.unreleased_projection(ALL_LIVE)
PROGRESS={rows[-1]['topic']:rows for rows in LIVE if rows[-1].get('topic')}
TOPIC_PAGES=[]
def release_mark(lang,version):
 ui=READ_UI[lang];pre=version['prerelease']
 assert type(pre) is bool
 return '<span class="release-mark '+('is-prerelease' if pre else 'is-release')+'" data-release-state="'+('prerelease' if pre else 'release')+'" title="'+E(ui['status'])+'">'+E(ui['pre'] if pre else ui['release'])+'</span>'
def scientific_status(c,lang,cur,*,catalogue=False):
 ui=READ_UI[lang];st=RESEARCH_STATUS[c['slug']]
 assert st['tag']==c['tag'] and st['version']==c['version'],(c['slug'],'research status must be reviewed for exact version')
 profile=st['publication_profile'];assert profile in ('NOTE','SHORT','FULL','LEGACY')
 # Never invent a new integer identity for an existing DOI or Git tag.
 version=c['version'].upper()
 if version.isdigit():version='V'+version
 if re.fullmatch(r'V\d+',version):display=version
 elif not catalogue:display=c['version']
 else:display=''
 pieces=[('<span class="research-version">'+E(display)+'</span>') if display else '','<span class="scientific-kind" data-scientific-status="'+E(scholarly.publication_kind(c))+'">'+E(ui['research_article'])+'</span>']
 return '<div class="research-status" data-status-version="'+E(c['tag'])+'">'+ ' <span aria-hidden="true">·</span> '.join(x for x in pieces if x)+'</div>'
def language_note(c,lang,cur,*,catalogue=False):
 ui=READ_UI[lang];originals=set(scholarly.SOURCE[c['w']])
 assert 'en' in originals
 if catalogue:
  if c.get('english_only'):return '<span class="language-availability">'+E(ui['only'])+'</span>'
  return '<span class="language-availability">'+E(ui['original'])+(' · '+E(ui['ru']) if 'ru' in originals else '')+'</span>'
 text=E(ui['original'])+(' · '+E(ui['ru']) if 'ru' in originals else ' · '+E(ui['only']))
 if lang not in originals:text+=' · '+E(ui['reader'])
 if c.get('english_only'):
  text+=' <span class="catalogue-language-links">'+E(ui['catalogue'])+': '+ ' · '.join(link(cur,route(l),native[l], ' lang="'+l+'"') for l in langs)+'</span>'
 return '<div class="language-note" data-manuscript-languages="'+','.join(sorted(originals))+'">'+text+'</div>'
def author_display(lang):return author_ru if lang=='ru' else author
def locale_nav(current,lang,slug):
 def l(code,label):return link(current,route(code,slug),label,' data-language="'+code+'" lang="'+code+'"'+(' aria-current="page"' if lang==code else ''))
 return '<div class="language-switch" aria-label="'+E(L[lang]['langs'])+'">'+l('en','EN')+l('ru','RU')+'<details class="other-langs"><summary aria-label="'+E(L[lang]['other'])+'">'+'<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.5" aria-hidden="true"><circle cx="12" cy="12" r="9"/><ellipse cx="12" cy="12" rx="4" ry="9"/><path d="M3 12h18"/></svg><svg class="locale-chevron" width="12" height="12" viewBox="0 0 12 12" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3 4.5 6 7.5 9 4.5"/></svg></summary><div>'+''.join(l(x,native[x]) for x in langs if x not in ('en','ru'))+'</div></details></div>'
def portal_asset_url(current,name):
 path=relative(current,name)
 # Content fingerprint avoids stale CSS/JS after a local refresh.
 return path+'?v='+sha((D/name).read_bytes())[:12] if indexing=='preview_noindex' else path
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
  meta+='<meta property="og:type" content="article"><meta property="og:title" content="'+E(title)+'"><meta property="og:description" content="'+E(c['summary'] if c.get('english_only') else discovery.m7_copy(c,lang,'summary',t[c['w'].lower()]))+'"><meta property="og:url" content="'+E(puburl(current))+'">'
 if locales:meta+='<link rel="describedby" type="application/json" href="'+relative(current,'research-index.json')+'">'
 return f'<!doctype html>\n<html lang="{lang}"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><meta name="robots" content="{integrity.robots_policy(indexing,locales)}"><title>{E(title)} | {brand}</title>{meta}<link rel="stylesheet" href="{relative(current,"vendor/katex/katex.min.css")}"><link rel="stylesheet" href="{portal_asset_url(current,"style.css")}"><link rel="stylesheet" href="{portal_asset_url(current,"portal.css")}"><link rel="stylesheet" href="{portal_asset_url(current,"reading-design.css")}"><script src="{portal_asset_url(current,"theme-init.js")}"></script><script defer src="{portal_asset_url(current,"portal.js")}"></script><script>document.documentElement.classList.add("reader-paint-pending");window.addEventListener("load",()=>document.documentElement.classList.remove("reader-paint-pending"),{{once:true}});</script></head><body><a class="skip" href="#content">{E(t["skip"])}</a><header class="site-header"><div class="shell masthead"><a class="wordmark" href="{relative(current,route(lang))}">{brand}</a><nav aria-label="{E(t["search"])}">{link(current,route(lang),t["search"])} <a href="https://orcid.org/0009-0009-0068-8582">ORCID</a></nav>{locale_nav(current,lang,slug) if locales and len(work_langs(slug))>1 else ""}<button class="theme-toggle" type="button" aria-label="{E(MODE_LABELS[lang][2])}" title="{E(MODE_LABELS[lang][2])}" aria-pressed="false"><svg class="moon-icon" width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M20.9 13.4A9 9 0 0 1 10.6 3.1a9 9 0 1 0 10.3 10.3Z"/></svg><svg class="sun-icon" width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" aria-hidden="true"><circle cx="12" cy="12" r="4"/><path d="M12 2v2m0 16v2M2 12h2m16 0h2M4.93 4.93l1.42 1.42m11.3 11.3 1.42 1.42m0-14.14-1.42 1.42M6.35 17.65l-1.42 1.42"/></svg></button></div></header><main id="content" class="shell">'
def footer(lang):return '</main><footer class="shell site-footer"><span>'+brand+'</span><a href="https://orcid.org/'+ORCID+'">ORCID</a></footer></body></html>\n'
def section(key,title,body):return f'<section id="{key}"><h2>{E(title)}</h2>{body}</section>'
def listlinks(current,items):return '<ul class="resource-list">'+''.join('<li>'+link(current,u,l)+'</li>' for u,l in items)+'</ul>'
def pdf_link(c,pdf):return c['slug']+'/'+pdf

def packing_proof_rows(c):
 # Work-scoped reader projection of the exact versioned proof index.
 if c['slug']!='multiplicative-triple-packings':return {}
 if c.get('packing_combined_pdf'):
  full=c['packing_combined_pdf']
  assert full=='Multiplicative-Triple-Packings.pdf' and full in c['pdfs'].values()
  base=site+c['slug']+'/'+full
  end=len(PdfReader(io.BytesIO(get(c,c['ref'],full))).pages)
  page_pattern=re.escape(base)+r'#page=([1-9]\d*)'
  pattern=r'^- \[([^\]]+) \(full PDF, p[.] ([1-9]\d*)\)\]\('+page_pattern+r'\)$'
  intro=r'^\[Article, page ([1-9]\d*)\]\('+page_pattern+r'\)$'
  groups={};heading=None;landings={}
  for line in text(c,c['ref'],'Proof-Index.en.md').splitlines():
   if line.startswith('## '):
    heading=line[3:];assert heading not in groups
    groups[heading]=[]
   elif line.startswith('- '):
    m=re.fullmatch(pattern,line);assert m,(c['slug'],line)
    title,label_page,target=m.groups()
    assert heading and label_page==target and 1<=int(target)<=end
    groups[heading].append((pdf_link(c,full)+'#page='+target,title+' (p. '+target+')'))
   elif line.startswith('[Article, page '):
    m=re.fullmatch(intro,line);assert m,(c['slug'],line)
    label_page,target=m.groups()
    assert heading and heading not in landings and label_page==target and 1<=int(target)<=end
    landings[heading]=target
  assert set(groups)==set(landings) and all(groups.values())
  return {'groups':groups,'anchors':{},'row_pattern':pattern}
 groups={}; by_anchor={}; heading=None
 # Readable corrections for v1.0.0 only; a successor index sets its own physical pages.
 first_release=c['ref']=='f8adfda6979b9b8d23fedb638a74ca09d1885754'
 page_corrections={'reduced-basis':14,'strips-and-random':23,'defect-and-prime-cardinality':19,'valuation-automaton':24} if first_release else {}
 pattern=r'^- \[([^\]]+)\]\(Proofs\.md#([a-z0-9-]+)\) · \[Supplement (I|II), page (\d+)\]\((Proof-Supplement-(?:I|II)\.en\.pdf)#page=(\d+)\)$'
 for line in text(c,c['ref'],'Proof-Index.en.md').splitlines():
  if line.startswith('## '):
   heading=line[3:];assert heading not in groups
   groups[heading]=[]
  elif line.startswith('- '):
   m=re.fullmatch(pattern,line);assert m,(c['slug'],line)
   title,anchor,number,page,pdf,target_page=m.groups()
   assert heading and anchor not in by_anchor and page==target_page and pdf==f'Proof-Supplement-{number}.en.pdf' and pdf in c['pdfs']
   page=str(page_corrections.get(anchor,int(page)))
   dst=pdf_link(c,pdf)+'#page='+page
   label=title+' ('+'Supplement '+number+', p. '+page+')'
   groups[heading].append((dst,label));by_anchor[anchor]=dst
 # These finer entry points address separate results within the same sections.
 extras=[
  ('Other finite theorems','Exact rectangular tiling criterion','I',10),
  ('General shapes and perfect prime fields','Perfect primes for arbitrary fixed cardinality','I',6),
  ('Convergence, pointwise and on average','Random-multiplier model','I',30),
 ]
 for topic,title,number,page in (extras if first_release else []):
  groups[topic].append((pdf_link(c,f'Proof-Supplement-{number}.en.pdf')+'#page='+str(page),f'{title} (Supplement {number}, p. {page})'))
 return {'groups':groups,'anchors':by_anchor,'row_pattern':pattern}

def packing_package_references(c,meta,lang,cur):
 # The article's original 12 retain their 1–12 numbers; append only new sources.
 rows={}
 inputs=[('Article',meta['references'])]
 for number in ('I','II'):
  filename=f'Proof-Supplement-{number}.en.tex'
  raw=text(c,c['ref'],filename).replace(r'\ensuremath{\ne}', '≠')
  count=len(re.findall(r'\\bibitem\{',raw))
  inputs.append(('Supplement '+number,scholarly.reference_entries(raw,c,count)))
 for source_label,references in inputs:
  for ref in references:
   key=ref['key'];prev=rows.get(key)
   if prev:
    assert prev['text']==ref['text'] and prev['urls']==ref['urls'],(c['slug'],'citation drift',key)
    prev['appears'].append(source_label)
   else:rows[key]={**ref,'appears':[source_label]}
 assert len({tuple(x['urls']) for x in rows.values()})==len(rows),(c['slug'],'duplicated citation target')
 count=len(meta['references'])
 return '<h3>References</h3><p class="source-note">'+str(count)+' references in the article (first '+str(count)+'), '+str(len(rows))+' distinct sources across the article and both supplements.</p><ol class="resource-list scholarly-references" lang="en">'+''.join('<li data-reference-key="'+E(x['key'])+'">'+E(x['text'])+' · '+' · '.join(link(cur,u,scholarly.reference_label(u,i,len(x['urls']))) for i,u in enumerate(x['urls']))+' <small>('+E(', '.join(x['appears']))+')</small></li>' for x in rows.values())+'</ol>'

def myerson_named_proof_page(c,ref,pdf,name):
 # Current PDFs carry named PDF destinations, not HTML element IDs. Extract
 # the physical pages from the exact PDF bytes rather than guessing offsets.
 if c['slug']!='myerson' or ref!=c['ref'] or not re.fullmatch(r'Supplement\.(?:en|ru)\.pdf',pdf):
  return None
 names=('full-line-proof','mixed-row-proof','inverse-line-proof')
 if name not in names:return None
 return myerson_proof_pages(c,pdf)[name]

def myerson_proof_pages(c,pdf):
 pages=c.setdefault('companion_pdf_page_cache',{})
 if pdf not in pages:
  reader=PdfReader(D/pdf_link(c,pdf))
  names=('full-line-proof','mixed-row-proof','inverse-line-proof')
  pages[pdf]={}
  for name in names:
   dest=reader.named_destinations.get(name)
   assert dest is not None,(c['slug'],c['ref'],pdf,name,'missing proof destination')
   page=reader.get_destination_page_number(dest)+1
   assert 1<=page<=len(reader.pages),(c['slug'],pdf,name,page)
   pages[pdf][name]=page
 return pages[pdf]

def companion_proof_rows(c,topic,lang='en'):
 if c['slug']=='myerson' and topic=='Sharp permutation-matrix support over the three-element field':
  pdf='Supplement.ru.pdf' if lang=='ru' else 'Supplement.en.pdf'
  pages=myerson_proof_pages(c,pdf)
  labels=(('Доказательство для целой строки','Доказательство для смешанной строки','Доказательство для обратной строки') if lang=='ru' else
          ('Full-line proof','Mixed-row proof','Inverse-line proof'))
  return [(pdf_link(c,pdf)+'#page='+str(page),label+' ('+str(page)+')') for label,page in zip(labels,pages.values(),strict=True)]
 if c['slug']=='grid-domination-parameters' and c['ref']=='7c66e74731fb1315a2f1aa4ddc5fad7de32705f6':
  # Verified physical section openings in v3.0.3. Distance six is not
  # proved in this supplement; its primary Article and source links stay.
  targets={
   'Broadcast domination on the truncated square tiling':[(2,'Corner-transfer certificate'),(6,'Unrestricted density and directed credits'),(8,'Explicit Boolean certificates')],
   'Disjunctive domination on Cartesian tori':[(15,'Long-torus proof and finite certificate summary')],
   'Integer-demand domination on path rectangles':[(10,'Open-rectangle estimates'),(16,'Fixed-demand perimeter'),(17,'Exact corner repairs and arbitrary-depth signed collars'),(19,'Periodic check and recurrence')],
  }
  return [(pdf_link(c,'Supplement.en.pdf')+'#page='+str(p),label+' (p. '+str(p)+')') for p,label in targets.get(topic,[])]
 return []

def packing_proof_list(c,cur,topic,lang='en'):
 rows=c.get('packing_proof_routes',{}).get('groups',{}).get(topic,[]) or companion_proof_rows(c,topic,lang)
 return listlinks(cur,rows) if rows else ''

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
 proof=c.get('packing_proof_routes',{}).get('anchors',{}).get(u.fragment)
 if proof and ref==c['ref'] and (u.path=='Proofs.md' or
     (u.netloc=='github.com' and u.path in ('/TimurAutomation/'+c['repo']+'/blob/'+ref+'/Proofs.md',
                                           '/TimurAutomation/'+c['repo']+'/blob/HEAD/Proofs.md'))):
  return relative(cur,proof)
 if u.scheme in ('http','https'):
  # Some public readers carry their own canonical Pages URL rather than a relative PDF path.
  canonical=urllib.parse.urlsplit(site+c['slug']+'/')
  if u.netloc==canonical.netloc and u.path.startswith(canonical.path):
   pdf=u.path.removeprefix(canonical.path)
   page=myerson_named_proof_page(c,ref,pdf,u.fragment)
   if page:return relative(cur,pdf_link(c,pdf))+'#page='+str(page)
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
  page=myerson_named_proof_page(c,ref,c['pdfs'][path],u.fragment)
  return relative(cur,dst)+('#page='+str(page) if page else '#'+u.fragment if u.fragment else '')
 tree=trees[(c['w'],ref)]
 if path not in tree and not path.endswith('/') and any(x.startswith(path+'/') for x in tree):
  return c['url']+'/tree/'+ref+'/'+path+('#'+u.fragment if u.fragment else '')
 if path in tree or (path.endswith('/') and any(x.startswith(path) for x in tree)):
  dst=evidence(c,ref,path);return relative(cur,dst)+('#'+u.fragment if u.fragment else '')
 # A stale link in source cannot silently become a broken local route.
 link_notes.append((cur,path,'unmapped original source link'));return c['url']+'/blob/'+ref+'/'+path+('#'+u.fragment if u.fragment else '')
def render(s,c,ref,name,cur,lang,statement=False):
 if name=='Proof-Index.en.md' and ref==c['ref'] and c.get('packing_proof_routes') and not c.get('packing_combined_pdf'):
  direct=c['packing_proof_routes']
  def point(m):
   title,anchor,number,_,_,_=m.groups()
   destination=direct['anchors'][anchor].removeprefix(c['slug']+'/')
   page=destination.split('#page=')[1]
   return f'- [{title} (Supplement {number}, p. {page})]({destination})'
  s=re.sub(direct['row_pattern'],point,s,flags=re.M)
 s=re.sub(r'(?<!\$)\[([A-Za-z0-9_]+[<>]=?[A-Za-z0-9_]+)\]\(([A-Za-z0-9_+\-]+)\)_\+',lambda m:'$['+m[1]+']('+m[2]+')_+$',s)
 # Preserve only explicit standalone inert anchors; arbitrary source HTML
 # remains disabled in Markdown. Never allow tags, attributes or scripts.
 anchors={}
 def anchor(m):
  name=m[1];assert name not in anchors.values(),(slug if 'slug' in locals() else name,'duplicate explicit anchor')
  key='PORTALSAFEANCHOR'+str(len(anchors)).zfill(6)+'TOKEN';assert key not in s
  anchors[key]=name;return '\n\n'+key+'\n\n'
 s=re.sub(r'(?m)^<a id="([A-Za-z0-9][A-Za-z0-9_.:-]*)"></a>[ \t]*$',anchor,s)
 tokens=md.parse(protect(discovery.reader_links(s,c)));n=0;heading_ids=set(anchors.values())
 def walk(ts):
  nonlocal n
  for i,t in enumerate(ts):
   if t.type=='link_open':t.attrSet('href',resolve(c,ref,name,cur,t.attrGet('href'),lang))
   elif t.type=='heading_open':
    if statement and t.tag=='h3':n+=1;t.attrSet('id','result-'+str(n))
    elif i+1<len(ts):
     base=re.sub(r'[^\w\- ]','',ts[i+1].content.lower()).replace(' ','-');heading_id=base;k=2
     while heading_id in heading_ids:heading_id=base+'-'+str(k);k+=1
     heading_ids.add(heading_id);t.attrSet('id',heading_id)
   if t.children:walk(t.children)
 walk(tokens)
 result=md.renderer.render(tokens,md.options,{})
 for key,name in anchors.items():
  marker='<p>'+key+'</p>';assert result.count(marker)==1,(name,'inert source anchor lost');result=result.replace(marker,'<a id="'+E(name)+'"></a>')
 return result.replace('<table>','<div class="table-scroll" tabindex="0"><table>').replace('</table>','</table></div>'),n
titles={};reader={}
for slug,c in C.items():
 titles[slug]={}
 if discovery.legacy_density(c):
  exact_reader=text(c,c['ref'],'README.md');discovery.bind_density_reader(c,exact_reader)
  exact_title=re.search(r'\\title\{([^{}]+)\}',text(c,c['ref'],'paper.tex'))
  assert exact_title,(slug,'missing canonical title')
 for lang in work_langs(slug):
  if discovery.legacy_density(c):titles[slug][lang]=exact_title[1] if c.get('m7_reader') else L[lang]['m7title'];continue
  name=c['reader'].format(lang);s=text(c,c['ref'],name)
  if c.get('tex_reader'):
   assert c.get('english_only') and lang=='en' and name==c['manuscript_source']
   s=importlib.import_module('portal-tex-reader').project(s,get(c,c['ref'],c['tex_reader']['pdf']),c,lambda name:get(c,c['ref'],name))
  if discovery.theorem_reader(c):s=s.replace('\r\n','\n')
  assert s.startswith('# ');titles[slug][lang]=s.splitlines()[0][2:].strip()
  headings=list(re.finditer(r'^## (.+)$',s,re.M));assert (len(headings)>=2 if discovery.theorem_reader(c) else len(headings)==2),(slug,lang)
  result_index=1
  if discovery.theorem_reader(c):
   assert headings[0][1].strip()=='Abstract'
   if c.get('reader_section'):
    matches=[i for i,m in enumerate(headings) if m[1].strip()==c['reader_section']]
    assert len(matches)==1 and matches[0]>0,(slug,'ambiguous scientific reader section')
    result_index=matches[0]
   else:assert headings[1][1].strip() in ('Main results','Statements and scope')
  abstract=s[headings[0].end():headings[result_index].start()].strip()
  # Only duplicate navigation lines; scientific definitions and paragraphs retained.
  abstract='\n'.join(x for x in abstract.splitlines() if not (x.lstrip().startswith(('[','- [')) and (re.search(r'README\.[^.]+\.md',x) or '.pdf)' in x or 'FORMAL-STATEMENT-INDEX' in x or '/releases/tag/' in x or 'PUBLIC-CITATION-INDEX.md)' in x)))
  if c['w']=='M10':
   # These literal ASCII expressions in all six canonical abstracts have the
   # same mathematical meaning; only the HTML presentation is typeset.
   mapping=[('beta(A) <= ceil(3n/2)',r'$\beta(A)\le\lceil 3n/2\rceil$'),('beta(n,3)',r'$\beta(n,3)$'),('beta(A)',r'$\beta(A)$'),('ceil(4n/3)',r'$\lceil4n/3\rceil$'),('n >= 6',r'$n\ge6$'),('F_3',r'$F_3$')]
   for old,new in mapping:assert old in abstract,(slug,lang,old)
   lookup=dict(mapping)
   abstract=re.sub('|'.join(re.escape(old) for old,new in mapping),lambda m:lookup[m[0]],abstract)
  reader[(slug,lang)]=(name,'' if discovery.theorem_reader(c) else abstract,s[headings[result_index].end():headings[result_index+1].start() if discovery.theorem_reader(c) and len(headings)>result_index+1 else len(s)].strip())
for slug,c in C.items():
 c['scholarly']=scholarly.load(c,text)
 c['packing_proof_routes']=packing_proof_rows(c)
 if c.get('registration'):assert c['registration']['title']==titles[slug]['en'],(slug,'registered title mismatch')
for slug,c in C.items():
 current=next(v for v in H[slug] if v['tag']==c['tag'])
 c['assets']=[{'name':a['name'],'size':a['size'],'sha256':a['digest'].split(':')[1]} for a in current['assets']]
 expected=next(row['current_publication']['assets'] for row in catalogue['projects'] if row['id']==c['repo']);assert {a['name']:(a['size'],a['sha256']) for a in expected}=={a['name']:(a['size'],a['sha256']) for a in c['assets']}
 for version in H[slug]:
  if version['tag']==c['tag']:continue
  for a in version['assets']:
   if a['name'].endswith('.pdf'):
    p=D/slug/'history'/version['tag']/a['name']
    if not p.is_file():
     # Release asset names can differ from their immutable repository paths.
     for ref,names in c.get('historical_sources',{}).items():
      matches=[name for name in names if name==a['name'] or c.get('pdfs',{}).get(name)==a['name']]
      for name in matches:
       raw=get(c,ref,name)
       if len(raw)==a['size'] and 'sha256:'+sha(raw)==a['digest']:put(p,raw);break
      if p.is_file():break
    raw=p.read_bytes();assert len(raw)==a['size'] and 'sha256:'+sha(raw)==a['digest']
 for a in c['assets']:
  if a['name'].endswith('.pdf'):
   p=D/slug/a['name']
   # New article-only bundles must be buildable without tracked generated PDFs.
   # The immutable Git blob must equal the actual released asset digest and size.
   if not p.is_file() or sha(p.read_bytes())!=a['sha256']:
    tree=trees[(c['w'],c['ref'])]
    paths=[k for k,v in c['pdfs'].items() if v==a['name'] and k in tree]
    if a['name'] in tree and a['name'] not in paths:paths.append(a['name'])
    raw=None
    for name in paths:
     candidate=get(c,c['ref'],name)
     if len(candidate)==a['size'] and sha(candidate)==a['sha256']:raw=candidate;break
    assert raw is not None,(slug,a['name'],'release/source PDF mismatch')
    put(p,raw)
   assert p.stat().st_size==a['size'] and sha(p.read_bytes())==a['sha256']
 c['page_counts']={n:len(PdfReader(D/slug/n).pages) for n in c['pdfs'].values()}
 title=titles[slug]['en'];key='bakhodirkhodzhaev2026'+slug.replace('-','')
 bib='@misc{'+key+',\n  author = {Bakhodirkhodzhaev, Timur},\n  title = {'+title+'},\n  year = {2026},\n  howpublished = {'+scholarly.publication_kind(c).capitalize()+'},\n  note = {Version '+c['version']+'; manuscript dated '+c['first']+('; revised '+c['rev'] if c['rev']!=c['first'] else '')+'},\n'+('  doi = {'+c['registration']['doi']+'},\n' if c.get('registration') else '')+'  url = {'+(c['registration']['doi_url'] if c.get('registration') else c['release'])+'}\n}\n'
 write(D/slug/'citation.bib',bib);c['bib']=bib

for c in C.values():c['discovery']=discovery.prepare(c,site,author,ORCID,work_langs(c['slug']),reader,titles,L,route,get,write,put,D,inputs)
assert set(TOPIC_SPEC)<=set(C)
for slug,rows in TOPIC_SPEC.items():
 c=C[slug];records=rd(D/slug/'statements.json')
 statements={r['number']:r for r in records['statements'] if r['language']=='en'}
 seen=set()
 for topic in rows:
  assert re.fullmatch(r'[a-z0-9]+(?:-[a-z0-9]+)*',topic['slug'])
  assert topic['results'] and not (seen&set(topic['results'])) and set(topic['results'])<=set(statements)
  seen.update(topic['results'])
  selected=[statements[i] for i in topic['results']]
  assert (topic['source_commit'],topic['source_tag'])==(c['ref'],c['tag']),(slug,'review topic on changed release')
  assert topic['statement_hashes']==[sha(r['source_markdown'].encode('utf8')) for r in selected],(slug,topic['slug'],'changed scientific statement')
  labels={'en':topic['title']}
  if len(selected)==1:
   labels.update({r['language']:r['title'] for r in records['statements'] if r['number']==selected[0]['number'] and r['language']!='en'})
  first_pdf=re.search(r'#page=(\d+)',selected[0]['source_markdown'])
  page=topic.get('pdf_page') or (int(first_pdf[1]) if first_pdf else None)
  path=slug+'/'+topic['slug']+'/index.html'
  TOPIC_PAGES.append({'path':path,'url':puburl(path),'work':slug,'title':topic['title'],'context':topic['context'],'language':'en','source_version':c['version'],'release_tag':c['tag'],'source_commit':c['ref'],'work_id':records['work_id'],'version_id':records['version_id'],'statement_ids':[r['id'] for r in selected],'results':topic['results'],'pdf_page':page,'labels':labels,'statement_hashes':topic['statement_hashes']})
 assert seen==set(statements),(slug,'unrepresented published primary statements',set(statements)-seen)
assert len({r['url'] for r in TOPIC_PAGES})==len(TOPIC_PAGES)
def topic_list(c,lang,cur,*,parent=False):
 rows=[r for r in TOPIC_PAGES if r['work']==c['slug']]
 if not rows:return ''
 label=READ_UI[lang]['topics']+' · '+str(len(rows))
 body='<div class="topic-links">'+''.join(link(cur,r['path'],r['labels'].get(lang,r['title'])+(' · EN' if lang!='en' else ''),' class="topic-link" lang="'+(lang if lang in r['labels'] else 'en')+'"') for r in rows)+'</div>'
 return catalogue_ui.topic_details(label,body,parent=parent)
def topic_background(row):
 topic=next((x for x in TOPIC_SPEC.get(row['work'],[]) if x['slug']==row['path'].split('/')[1]),{})
 if topic.get('definitions'):return topic['definitions']
 if C[row['work']].get('topic_definitions'):
  return C[row['work']]['topic_definitions']
 # Mathematical definitions transcribed from the exact published source.
 # Shared context is generated once and reused; no independent proof source.
 dom=r"For a finite graph $G$, $N[v]$ denotes the closed neighborhood of $v$. A dominating set intersects every $N[v]$. It is independent when no edge joins two selected vertices. The minimum sizes are $\gamma(G)$ and $i(G)$, respectively, and $\gamma(G)\le i(G)$."
 ring=r"Let $T=\{0,1,2\}^2\setminus\{(1,1)\}$ and let $H\subseteq\mathbb Z^2$ be a finite coarse mask, with $B=|H|$. The vertices of $G(H)$ are $(3a+u,3b+v)$ for $(a,b)\in H$ and $(u,v)\in T$. Edges join distinct vertices at Manhattan distance one. A side midpoint of a block is called a port. A complete frame contains the boundary of its coarse rectangle; a full rectangle contains every coarse cell."
 counts=r"The numbers $c_o(G)$ and $c_i(G)$ count the subsets attaining the ordinary and independent minima, respectively, not their symmetry orbits."
 if row['work']=='domination':
  if row['results']==[11]:return dom+"\n\n"+counts
  extra=""
  if row['results'][0]<=4:
   extra=r" A source has neither a west nor a north neighbor in the mask; a sink has neither an east nor a south neighbor. Their counts are $s,t$, and $s',t'$ are obtained after reflection of one coordinate."
  return dom+"\n\n"+ring+extra+"\n\n"+counts
 if row['work']=='grid-domination-parameters':
  if row['results']==[14,15]:return r"On $G=P_m\times P_n$, integer weights are nonnegative and their sum on each closed neighborhood is at least the demand $q$. The objective is the minimum total weight, denoted $\Gamma_q(G)$."
  return r"On the truncated square tiling, a tower at distance $d$ contributes $(t-d)_+$, and reception at each vertex must be at least $r$. Towers form a binary vertex set. The rectangular graph is the induced union of an $m$ by $n$ rectangle of octagonal faces. Infinite density refers to unrestricted broadcasts measured on face windows."
 if row['work']=='recursive-perforated-graphs':return dom+("\n\n"+ring if row['results']==[1] else "")
 assert row['work']=='identifying-codes',(row['work'],'topic definitions required; never inherit unrelated mathematical context')
 return r"An identifying code $C\subset V$ has nonempty and pairwise distinct intersections $N[v]\cap C$ for all vertices of the grid. For the graph-distance ball $B_r(w)$, the published article defines the code density by $\rho(C)=\inf_w\limsup_{r\to\infty}|C\cap B_r(w)|/|B_r(w)|$, and the minimum density is the infimum over identifying codes. The lower estimates in the manuscript also hold for the lower limit at each center. The bounds and their mathematical scope are taken from the selected version of the article; see the manuscript for attribution."
def visible_notes():
 from datetime import date as iso_date
 assert NOTES.get('schema')=='research-notes/v1'
 ids=set();rows=[]
 for n in NOTES['notes']:
  assert re.fullmatch(r'[a-z0-9][a-z0-9-]{0,100}',n['id']) and n['id'] not in ids,n
  ids.add(n['id'])
  assert iso_date.fromisoformat(n['date']).isoformat()==n['date']
  assert n['title'].strip() and n['text'].strip() and n['lang'] in L
  assert n['visibility'] in ('draft','published')
  assert n['status'] in ('observation','progress','conjecture','preliminary')
  assert not n.get('article') or n['article'] in C
  if n['visibility']=='published':
   assert n.get('owner_approval') and n.get('publication_date'),('no public Note without authorization',n['id'])
   assert iso_date.fromisoformat(n['publication_date']).isoformat()==n['publication_date']
   rows.append(n)
  elif indexing=='preview_noindex':rows.append(n)
 return sorted(rows,key=lambda n:(n['date'],n['id']),reverse=True)
def notes_catalogue(lang,cur):
 ui=READ_UI[lang]
 rows=visible_notes()
 for history in LIVE:
  e=history[-1]
  if e.get('article'):
   slug=e['article']
   e['_article_title']={l:titles[slug][l if l in work_langs(slug) else 'en'] for l in ('ru','en')}
   e['_article_home']={l:route(l if l in work_langs(slug) else 'en',slug) for l in langs}
 out='<section class="notes-catalogue research-catalogue" data-catalogue-view="research" aria-labelledby="research-progress"><h2 class="sr-only" id="research-progress">'+E(live.notes_heading(lang))+'</h2><span id="research-notes"></span>'+live.catalogue(LIVE,lang,cur,relative,date)
 if not rows:return out+('' if LIVE else '<p class="notes-empty">'+E('Новых заметок пока нет.' if lang=='ru' else 'No research notes yet.')+'</p>')+'</section>'
 for n in rows:
  out+='<article class="research-note" id="note-'+E(n['id'])+'" lang="'+E(n['lang'])+'"><div class="note-date">'+date(n['date'],lang)+(' · '+E(ui['note_draft']) if n['visibility']=='draft' else '')+' · '+E(ui['note_'+n['status']])+'</div><h3>'+E(n['title'])+'</h3>'
  # Notes are intentionally plain text; no unsafe HTML, new citation metadata or formal proof package.
  out+='<div class="note-text">'+''.join('<p>'+E(t).replace('\n','<br>')+'</p>' for t in n['text'].split('\n\n') if t.strip())+'</div>'
  if n.get('article'):
   slug=n['article'];target=lang if lang in work_langs(slug) else 'en'
   out+='<p class="note-article">'+link(cur,route(target,slug),titles[slug][target])+'</p>'
  out+='</article>'
 return out+'</section>'

def topic_catalogue(lang,cur):
 ui=READ_UI[lang]
 out='<section class="topic-catalogue" data-catalogue-view="topics" aria-labelledby="research-topics"><h2 class="sr-only" id="research-topics">'+E(ui['topic_catalogue'])+' <span>'+str(len(TOPIC_PAGES)+sum(s not in TOPIC_SPEC for s in C))+'</span></h2>'
 for slug,c in sorted(C.items(),key=lambda kv:kv[1]['public'],reverse=True):
  target=lang if lang in work_langs(slug) else 'en'
  rows=[r for r in TOPIC_PAGES if r['work']==slug]
  if not rows:
   rows=[{'path':route(target,slug),'title':titles[slug][target],'labels':{target:titles[slug][target]},'context':'','language':target}]
  group=[]
  for r in rows:
   title=r['labels'].get(lang,r['title']);label=title+(' · EN' if lang!='en' and r['language']=='en' else '')
   group.append((r['title'],link(cur,r['path'],label)))
  out+=catalogue_ui.topic_group(slug,link(cur,route(target,slug),titles[slug][target]),titles[slug][target]+' '+titles[slug]['en'],group)
 return out+'</section>'
def progress_block(lang,cur,topic=None):
 # Same source-backed card on catalogue and existing topic page; not an article.
 rows=[PROGRESS[topic]] if topic in PROGRESS else LIVE if topic is None else []
 out=''
 for history in rows:
  e=history[-1];target=''
  if e.get('topic') and e.get('article') and topic is None:
   target=e['article']+'/'+e['topic']+'/index.html#working-result'
  elif e.get('article') and topic is None:
   slug=e['article'];target=route(lang if lang in work_langs(slug) else 'en',slug)
  article_link=link(cur,target,titles[e['article']].get(lang,titles[e['article']]['en'])) if target else None
  out+='<p class="resource-links">'+link(cur,live.route(lang,e['id']),live.READER[lang][7])+'</p>'
 return out

def topic_page(row):
 slug=row['work'];c=C[slug];cur=row['path'];title=row['title'];parent=route('en',slug)
 # A WebPage about a version-scoped result, never a fake second ScholarlyArticle.
 head=header(cur,'en',title,slug,locales=False)
 ld={'@context':'https://schema.org','@type':'WebPage','@id':row['url']+'#page','url':row['url'],'name':title,'description':row['context'],'inLanguage':'en','isPartOf':{'@id':row['work_id']},'about':[{'@id':x} for x in row['statement_ids']],'author':{'@id':'https://orcid.org/'+ORCID}}
 meta='<link rel="canonical" href="'+E(row['url'])+'"><link rel="alternate" hreflang="en" href="'+E(row['url'])+'"><link rel="alternate" hreflang="x-default" href="'+E(row['url'])+'"><meta name="description" content="'+E(row['context'])+'"><script type="application/ld+json">'+json.dumps(ld,ensure_ascii=False).replace('<','\\u003c')+'</script>'
 head=head.replace('content="noindex,nofollow"','content="'+integrity.robots_policy(indexing,True)+'"',1).replace('</head>',meta+'</head>',1)
 doc=rd(D/slug/'statements.json')
 records={r['number']:r for r in doc['statements'] if r['language']=='en'}
 content='<div class="breadcrumb">'+link(cur,parent,titles[slug]['en'])+' / Research topic</div><article class="topic-article"><header class="paper-header"><h1>'+E(title)+'</h1><p class="byline">'+link(cur,'https://orcid.org/'+ORCID,author)+'</p><p class="source-note">'+link(cur,parent,titles[slug]['en'])+' · '+E(c['version'])+('</p><p class="article-doi">DOI '+link(cur,c['registration']['doi_url'],c['registration']['doi']) if c.get('registration') else '')+'</p></header><div class="topic-layout"><div class="topic-reading">'+('<div id="working-result">'+progress_block('en',cur,row['path'].split('/')[1])+'</div>' if row['path'].split('/')[1] in PROGRESS else '')+'<section id="context"><h2>Problem</h2><p>'+E(row['context'])+'</p></section><section id="definitions"><h2>Definitions and scope</h2>'+render(topic_background(row),c,c['ref'],records[row['results'][0]]['source_path'],cur,'en')[0]+'</section><section id="result"><h2>Result</h2>'
 for n in row['results']:
  rec=records[n]
  if rec['kind']=='density_bound':
   content+='<div class="table-scroll"><table><thead><tr><th>Lower bound</th><th>Upper bound</th></tr></thead><tbody><tr><td>'+E(rec['lower_bound'])+'</td><td>'+E(rec['upper_bound'])+'</td></tr></tbody></table></div>'
   content+='<p>'+('The density is exact.' if rec['exact'] else 'The exact density is not determined by these bounds.')+'</p>'
   if rec.get('proof_path'):
    assert rec['proof_path'] in trees[(c['w'],c['ref'])],(slug,rec['proof_path'])
    content+='<p class="resource-links">'+link(cur,evidence(c,c['ref'],rec['proof_path']),'Certificate and reproduction instructions')+'</p>'
   content+='<p>See the versioned manuscript for comparison with earlier bounds and attribution.</p>'
  else:
   body,_=render(rec['source_markdown'],c,c['ref'],rec['source_path'],cur,'en')
   content+=body
 content+='</section><section id="proof"><h2>Proof</h2>'
 pdf=pdf_link(c,discovery.article_pdf(c))
 if row['pdf_page']:pdf+='#page='+str(row['pdf_page'])
 proof_list=packing_proof_list(c,cur,title)
 content+=('<p>Open the full proof at its page in the supplement.</p>'+proof_list if proof_list else '')+'<p class="topic-primary-action">'+link(cur,pdf,'Article · PDF' if proof_list else 'Proof · PDF')+'</p><p class="resource-links">'+link(cur,parent+'#verification','Verification')+' · '+link(cur,parent+'#materials','Sources')+' · '+link(cur,parent+'#citation','References')+'</p></section></div><aside class="topic-aside"><div class="aside-block"><h2>Article</h2><p>'+link(cur,parent,titles[slug]['en'])+'</p><p>'+link(cur,pdf_link(c,discovery.article_pdf(c)),'PDF')+' · '+link(cur,c['url'],'GitHub')+(' · '+link(cur,c['registration']['doi_url'],'DOI') if c.get('registration') else '')+'</p></div><div class="aside-block"><h2>Related topics</h2><div class="topic-links">'+''.join(link(cur,r['path'],r['title'],' class="topic-link"') for r in TOPIC_PAGES if r['work']==slug and r['path']!=cur)+'</div></div></aside></div></article>'
 return head+content+footer('en')


PAGE_UNIT={'en':'pp.','ru':'стр.','es':'págs.','ja':'ページ','zh-Hans':'页','zh-Hant':'頁'}
FULL_VIEW={'en':'Continuous reading','ru':'Непрерывное чтение','es':'Lectura continua','ja':'通読','zh-Hans':'连续阅读','zh-Hant':'連續閱讀'}
def file_items(c,lang,cur):
 t=L[lang];rows=[];assets={a['name']:a for a in c['assets']};names=list(c['pdfs'].values())
 if lang=='ru':names.sort(key=lambda x:('.ru.' not in x,'Supplement' in x))
 for n in names:
  is_supplement=n.startswith(("Supplement","Proof-Supplement-"))
  label=(t['supp'] if is_supplement else t['paper'])+' · '+(t['russian'] if '.ru.' in n else t['english'])
  if lang=='ru':label=(t['supp'] if is_supplement else t['paper'])+(' на русском' if '.ru.' in n else ' на английском')
  if lang=='en':label=('Russian ' if '.ru.' in n else 'English ')+('supplement' if is_supplement else 'article')
  part=re.fullmatch(r'Proof-Supplement-([IVXLCDM]+)\.[a-z-]+\.pdf',n)
  if part:label+=' '+part[1]
  pages=c['page_counts'][n]
  if lang=='en' and c['slug']=='multiplicative-triple-packings' and c.get('packing_combined_pdf'):
   if n==c['packing_combined_pdf']:label='Full article and proofs PDF'
   elif n=='Multiplicative-Triple-Packings-Short.pdf':label='Short article PDF'
  rows.append('<li>'+link(cur,pdf_link(c,n),label,' class="pdf-link"')+'<small>'+str(pages)+' '+PAGE_UNIT[lang]+' · '+link(cur,pdf_link(c,n),t['download'],' download')+'</small></li>')
 return '<ul class="file-list">'+''.join(rows)+'</ul>'
def m7_table(t,c):
 return '<div class="table-scroll" tabindex="0"><table><thead><tr>'+''.join('<th>'+E(t[x])+'</th>' for x in ('grid','lower','upper'))+'</tr></thead><tbody>'+''.join('<tr id="result-'+str(i+1)+'"><th>'+E(discovery.density_label(item,t))+'</th><td>'+E(item['lower'])+'</td><td>'+E(item['upper'])+'</td></tr>' for i,item in enumerate(c['density_rows']))+'</tbody></table></div>'
def paper(lang,slug,c):
 t=L[lang];extra=EXTRA[lang];cur=route(lang,slug);i=list(C).index(slug);title=titles[slug][lang]
 out=header(cur,lang,title,slug,True)+'<div class="breadcrumb">'+link(cur,route(lang),t['all'])+'</div>'
 out+='<article class="manuscript"><header class="paper-header"><p class="discipline">'+E(c['discipline'] if c.get('english_only') else t['discipline'][i])+'</p><h1>'+E(title)+'</h1><div class="paper-byline"><a href="https://orcid.org/'+ORCID+'">'+E(author_display(lang))+'</a><span aria-hidden="true">·</span>'+date(c.get('rev') or c['public'],lang)+'</div><div class="paper-actions">'
 originals=set(scholarly.SOURCE[c['w']])
 for code in sorted(originals,key=lambda x:(x!=lang,x)):
  pdf=discovery.article_pdf(c,code)
  out+=link(cur,pdf_link(c,pdf),'PDF '+code.upper(),' class="primary-pdf" lang="'+code+'"')
 if c.get('registration'):out+=link(cur,c['registration']['doi_url'],'DOI',' title="'+E(c['registration']['doi'])+'"')
 out+=link(cur,c['url'],'GitHub')
 if lang not in originals:out+='<span class="reader-language" title="'+E(READ_UI[lang]['reader'])+'">PDF: '+', '.join(x.upper() for x in sorted(originals))+'</span>'
 out+='</div></header>'+topic_list(c,lang,cur)+('<p class="resource-links">'+link(cur,route(lang)+'?catalogue=research',live.labels(lang)['heading'])+'</p>' if any(rows[-1].get('article')==slug for rows in LIVE) else '')

 nav=[('abstract','abstract'),('results','results'),('verification','verification'),('materials','materials'),('citation','cite')]
 out+='<div id="reading-nav-start" aria-hidden="true"></div><nav class="article-nav" aria-label="'+E(t['details'])+'">'+''.join(link(cur,'#'+k,t[l]) for k,l in nav)+link(cur,'#all',READ_UI[lang]['full'],' class="all-sections" data-full-label="'+E(READ_UI[lang]['full'])+'" data-compact-label="'+E(READ_UI[lang]['compact'])+'"')+'</nav><div class="paper-layout" id="all"><div class="paper-text">'
 if discovery.legacy_density(c):
  ab='<p>'+E(discovery.m7_copy(c,lang,'summary',t['m7']))+'</p><p>'+E(discovery.m7_copy(c,lang,'note',t['m7note']))+'</p>';res=m7_table(t,c)+'<p>'+E(discovery.m7_copy(c,lang,'scope',t['m7scope']))+'</p>';n=len(c['density_rows']);name='README.md'
 else:
  name,abstract,statements=reader[(slug,lang)]
  abstract=scholarly.remaining_reader_context(abstract,c['scholarly']['abstracts'].get(lang))
  if c.get('reader_format')=='theorem-markdown' and lang!='en':abstract=discovery.m7_copy(c,lang,'summary',t['m7'])+'\n\n'+discovery.m7_copy(c,lang,'note',t['m7note'])+'\n\n'+discovery.reader_language_note(lang)
  ab,_=render(discovery.reader_editorial_text(abstract),c,c['ref'],name,cur,lang);res,n=render(statements,c,c['ref'],name,cur,lang,True)
  assert n==c.get('statement_count',12 if c['w']=='M10' else 11)
 if not discovery.legacy_density(c):res=compact_results(res,n,lang)
 original=c['scholarly']['abstracts'].get(lang);display_abstract=discovery.reader_editorial_text(original)
 if original:
  original_html,_=render(display_abstract,c,c['ref'],scholarly.SOURCE[c['w']][lang],cur,lang)
  ab='<div class="manuscript-abstract">'+original_html+'</div>'+('<details class="reader-guide"><summary>'+E(scholarly.LABELS[lang][1])+'</summary>'+ab+'</details>' if ab.strip() else '')
 out+=section('abstract',t['abstract'] if original and display_abstract==original else scholarly.LABELS[lang][6],ab)+section('results',t['results'],res)
 reader_stats.append({'page':cur,'statements':n,'source':name})
 docs=[(evidence(c,c['ref'],name),label) for name,label in c['evidence_docs']] if c.get('english_only') else [(evidence(c,c['ref'],name),t['proofs'][k]) for name,k in c['docs']]
 if c.get('packing_proof_routes'):
  docs=[(pdf_link(c,n),label) if n in c['pdfs'] else (u,label) for (n,_),(u,label) in zip(c['evidence_docs'],docs,strict=True)]
  direct_proofs='<h3>Full proofs in the supplements</h3>'+''.join('<details><summary>'+E(title)+'</summary>'+packing_proof_list(c,cur,title)+'</details>' for title in c['packing_proof_routes']['groups'])
 elif c['slug'] in ('grid-domination-parameters','myerson'):
  if c['slug']=='grid-domination-parameters':
   docs=[(pdf_link(c,c['pdfs'][n]),label) if n in c['pdfs'] else (u,label) for (n,_),(u,label) in zip(c['evidence_docs'],docs,strict=True)]
  topics=[row['title'] for row in TOPIC_PAGES if row['work']==slug]
  groups=[(title,packing_proof_list(c,cur,title,lang)) for title in topics]
  if c['slug']=='myerson' and lang=='ru': heading='Полные доказательства в приложении'
  else:heading='Full proofs in the supplement'
  direct_proofs='<h3>'+E(heading)+'</h3>'+''.join('<details><summary>'+E(title)+'</summary>'+body+'</details>' for title,body in groups if body) if any(body for _,body in groups) else ''
 else:direct_proofs=''
 related=c['related'] if c.get('english_only') else [ [('https://mathoverflow.net/a/499014','Myerson'),('https://doi.org/10.2307/2589146','Leep–Myerson (1999)'),('https://github.com/MstfOztrk/semimagic-permutation-length/blob/a954850fea6d870bb708b9d26279303ad5613295/paper/semimagic-permutation-length-en.pdf','Öztürk (2026)')], [('https://oeis.org/A291775','OEIS A291775'),('https://github.com/lefttosolve2/open-math-agents/pull/77207','Left to Solve'),('https://isitsolved.com/journal/2611.00403/the-domination-number-of-the-finite-sierpinski-carpet-graph','IIS:2611.00403')], [('https://arxiv.org/abs/2610.32192v4','Sampaio'),('https://doi.org/10.5281/zenodo.24136377','Tsujimura'),('https://doi.org/10.3233/FI-242186','Salo–Törmä')] ][i]
 if c['w']=='M7' and c.get('m7_reader'):
  related=[(u,r['text']) for r in c['scholarly']['references'] for u in r['urls']]
 out+=section('verification',t['verification'],'<p>'+E(discovery.reader_editorial_text(c['evidence_text'] if c.get('english_only') else discovery.m7_copy(c,lang,'evidence',t['evidence'][i])))+'</p>'+direct_proofs+listlinks(cur,docs)+('<h3>'+E(extra['related'])+'</h3><p>'+E(c['related_text'] if c.get('english_only') else discovery.m7_copy(c,lang,'related',extra['relatedText'][i]))+'</p><p class="resource-links">'+' · '.join(link(cur,u,l) for u,l in related)+'</p>' if related or (c['related_text'] if c.get('english_only') else discovery.m7_copy(c,lang,'related',extra['relatedText'][i])) else '')+'<p>'+E(c['ai_text'] if c.get('english_only') else extra['ai'][i])+'</p>')
 files=file_items(c,lang,cur);downloads=[]
 for a in c['assets']:
  if a['name'].endswith('.pdf'):continue
  label=(t['proof'] if 'Proof-Exports' in a['name'] or 'supplement-public' in a['name'] or a['name']=='Proof-Material.zip' else t['source'] if a['name'].endswith('.zip') else a['name'])
  u=c['url']+'/releases/download/'+c['tag']+'/'+a['name']
  downloads.append('<li>'+link(cur,u,label if label==a['name'] else label+' · '+a['name'])+'<small>'+str(round(a['size']/1024))+' KB</small></li>')
 out+=section('materials',t['materials'],'<p>'+E(c['pdf_note'] if c.get('english_only') else discovery.m7_copy(c,lang,'note',t['m7note']) if c['w']=='M7' else t['pdfnote'])+'</p>'+files+'<h3>'+E(READ_UI[lang]['files'])+'</h3><ul class="material-list">'+''.join(downloads)+'</ul><p class="resource-links">'+link(cur,c['url'],t['repository'])+' · '+link(cur,c['release'],t['release'])+' · '+link(cur,'#rights',t['rights'])+'</p><details class="machine-files"><summary>'+E(READ_UI[lang]['sources'])+' · JSON / TeX</summary>'+listlinks(cur,[(slug+'/'+discovery.reader_name(lang),discovery.LABELS[lang][1]+' · Markdown'),(slug+'/metadata.jsonld',discovery.LABELS[lang][3]+' · JSON-LD'),(slug+'/statements.json',t['results']+' · JSON'),(slug+'/linkset.json','Linkset · JSON')]+[(a['url'].removeprefix(site),discovery.LABELS[lang][2]+' · '+a['language']+' · '+a['url'].split('/')[-1]) for a in c['discovery']['assets'] if a['role'].endswith('_source')])+'</details>')
 orig=[(evidence(c,c['ref'],'CITATION.cff'),t['proofs'][6])]
 if c['w']=='M10':orig.append((evidence(c,c['ref'],'CITATION.bib'),t['proofs'][7]))
 out+=section('citation',t['cite'],'<p>'+E(author+'. '+titles[slug]['en']+'. '+c['version']+' (2026).')+'</p>'+('<p class="source-note">'+E(t['bibnote'])+' '+link(cur,c['registration']['doi_url'],c['registration']['doi'])+' · '+link(cur,'https://doi.org/'+c['registration']['concept_doi'],t['conceptdoi'])+'</p>' if c.get('registration') else '')+'<div class="citation-box"><div class="citation-actions"><span>BibTeX</span><button type="button" class="copy-bib" data-copied="'+E(t['copied'])+'" data-fail="'+E(t['fail'])+'">'+E(t['copy'])+'</button>'+link(cur,slug+'/citation.bib',t['download'],' download')+'</div><pre><code id="bibtex">'+E(c['bib'])+'</code></pre><span class="copy-status" role="status"></span></div>'+listlinks(cur,orig)+((packing_package_references(c,c['scholarly'],lang,cur)) if c.get('packing_proof_routes') else scholarly.citation_markup(c['scholarly'],lang,link,cur)))
 hist='<p>'+E(c['change_text'] if c.get('english_only') else discovery.m7_copy(c,lang,'changes',extra['changes'][i]))+'</p><div class="version-list">'
 for version in H[slug]:
  tag=version['tag'];current=tag==c['tag'];title=extra['current'] if current else extra['previous'];hist+='<details'+(' open' if current else '')+'><summary><strong>'+E(title)+' · '+E(tag)+'</strong> '+date(version.get('calendar_date',version['published_at'][:10]),lang)+'</summary><ul class="resource-list">'
  for a in version['assets']:
   u=(slug+'/'+a['name'] if current else slug+'/history/'+tag+'/'+a['name']) if a['name'].endswith('.pdf') else a['url']
   hist+='<li>'+link(cur,u,a['name'])+' <small>'+str(round(a['size']/1024))+' KB</small></li>'
  hist+='</ul><p class="resource-links">'+link(cur,version['url'],t['release'])
  if version.get('registration'):
   old=version['registration'];assert old['state']=='findable' and old['release_url']==version['url'] and old['doi_url']=='https://doi.org/'+old['doi']
   hist+=' · '+link(cur,old['doi_url'],'DOI')
  hist+='</p></details>'
 hist+='</div>'
 # History is retained in release data, not in the reader.
 license_names=['LICENSE','LICENSING.md','THIRD-PARTY-NOTICES.md'] if discovery.theorem_reader(c) else ['LICENSE','LICENSE-CC-BY-4.0.txt','NOTICE.md'] if c['w']=='M7' else ['LICENSE','LICENSE-ARTICLE.txt','THIRD-PARTY-NOTICES.md']
 tree=trees[(c['w'],c['ref'])]
 if 'LICENSE' not in tree and 'LICENSE.md' in tree:license_names[0]='LICENSE.md'
 lic=[(evidence(c,c['ref'],name),t['proofs'][8+j]) for j,name in enumerate(license_names) if name in tree]
 assert lic,(slug,'license or attribution link required')
 out+=section('rights',t['rights'],'<p>'+E(c['rights_text'] if c.get('english_only') else extra['rightsText'][i])+'</p>'+listlinks(cur,lic)+'<p class="resource-links">'+link(cur,'#materials',t['materials'])+'</p>')+ '</div><aside class="paper-aside" aria-label="'+E(t['materials'])+'"><div class="aside-block">'+files+'</div></aside></div></article>'+footer(lang)
 return out
for lang,t in L.items():
 cur=route(lang);out=header(cur,lang,t['home'])+'<header class="home-intro"><h1>'+E(t['home'])+'</h1></header><div class="catalogue-search" hidden><label class="sr-only" for="research-search">'+E(READ_UI[lang]['search_topics'])+'</label><input id="research-search" type="search" placeholder="'+E(READ_UI[lang]['search_hint'])+'" autocomplete="off"><p id="research-empty" role="status" hidden>'+E(READ_UI[lang]['empty_topics'])+'</p></div><nav class="catalogue-views" hidden aria-label="'+E(READ_UI[lang]['topic_catalogue'])+'"><button type="button" data-catalogue-mode="works" aria-pressed="true">'+E(READ_UI[lang]['publications'])+' · '+str(len(C))+'</button><button type="button" data-catalogue-mode="topics" aria-pressed="false">'+E(READ_UI[lang]['topic_catalogue'])+' · '+str(len(TOPIC_PAGES)+sum(s not in TOPIC_SPEC for s in C))+'</button><button type="button" data-catalogue-mode="research" aria-pressed="false">'+E(live.notes_heading(lang))+'</button></nav><section class="works" data-catalogue-view="works" aria-labelledby="works"><h2 class="sr-only" id="works">'+E(t['papers'])+' <span>2026</span></h2><ol class="paper-list">'
 # New research first; keep original locale-array indices and stable ties.
 for i,(slug,c) in sorted(enumerate(C.items()),key=lambda row:row[1][1]['public'],reverse=True):
  target_lang=lang if lang in work_langs(slug) else 'en'
  pdf=discovery.article_pdf(c,target_lang)
  out+=catalogue_ui.card(slug,date(c['public'],lang,True)+('<small>'+E(t['revised'])+' '+date(c['rev'],lang,True)+'</small>' if c['rev']!=c['first'] else ''),c['discipline'] if c.get('english_only') else t['discipline'][i],link(cur,route(target_lang,slug),titles[slug][target_lang]+(' · EN' if target_lang!=lang else '')),READ_UI[lang]['recursive_summary'] if c.get('english_only') and slug=='recursive-perforated-graphs' else c['summary'] if c.get('english_only') else discovery.m7_copy(c,lang,'summary',t[c['w'].lower()]),link(cur,route(target_lang,slug),t['abstract'])+' '+link(cur,route(target_lang,slug)+'#results',t['results'])+' '+link(cur,pdf_link(c,pdf),'PDF · '+('RU' if '.ru.' in pdf else 'EN'))+' '+link(cur,route(target_lang,slug)+'#verification',t['verification']),topic_list(c,lang,cur))
 out+='</ol></section>'+topic_catalogue(lang,cur)+notes_catalogue(lang,cur)+footer(lang)
 generated[cur]=out
 for slug,c in C.items():
  if lang in work_langs(slug):generated[route(lang,slug)]=paper(lang,slug,c)
for row in TOPIC_PAGES:generated[row['path']]=topic_page(row)
# Research reader routes are a projection of the existing stream; no article metadata/DOI.
for lang in langs:
 for history in LIVE:
  e=history[-1];cur=live.route(lang,e['id']); title=e['text'].get(lang,e['text']['en'])['title']
  head=header(cur,lang,title,locales=False)
  nav=locale_nav(cur,lang,'')
  for l in langs:
   nav=nav.replace('href="'+E(relative(cur,route(l)))+'"','href="'+E(relative(cur,live.route(l,e['id'])))+'"')
  head=head.replace('<button class="theme-toggle"',nav+'<button class="theme-toggle"',1)
  back=link(cur,route(lang)+'?catalogue=research','← '+live.READER[lang][0],' data-research-return')
  related=''
  if e.get('article'):
   slug=e['article']; target=lang if lang in work_langs(slug) else 'en'
   e['_article_href']=relative(cur,route(target,slug))
   related=link(cur,route(target,slug),titles[slug][target])
   if e.get('topic'):
    topic=next(r for r in TOPIC_PAGES if r['work']==slug and r['path'].split('/')[1]==e['topic'])
    related+='<p>'+link(cur,topic['path'],topic['labels'].get(lang,topic['title']))+'</p>'
  if e.get('portfolio_parent'):
   parent=next(r[-1] for r in LIVE if r[-1]['id']==e['portfolio_parent'])
   back=link(cur,live.route(lang,parent['id'])+'#subresult-'+e['id'],'← '+parent['text'].get(lang,parent['text']['en'])['title'])
  siblings=''.join('<p>'+link(cur,live.route(lang,x['id']),x['text'].get(lang,x['text']['en'])['title'])+'</p>' for x in live.related_roots(e,LIVE))
  e.pop('_private_proof_href',None);e.pop('_private_note_href',None)
  if indexing=='preview_noindex' and args.research_progress and e['visibility']=='draft':
   rendered_refs={}
   for field,record in (('proof',e.get('proof_outline')),('note',e.get('note'))):
    if not record:continue
    ref=record['ref']
    if ref in rendered_refs:
     e['_private_'+field+'_href']=rendered_refs[ref];continue
    pin=e['evidence'][ref];root=args.research_source_root.resolve();source=(root/pin['path']).resolve()
    assert source.is_relative_to(root) and source.is_file() and sha(source.read_bytes())==pin['sha256']
    # Explicitly private, exact source record; no raw Markdown links executed.
    proof_cur=posixpath.join(posixpath.dirname(cur),field+'-source.html')
    rendered_refs[ref]=e['_private_'+field+'_href']=relative(cur,proof_cur)
    raw=source.read_text(encoding='utf-8-sig');label='Исходный математический материал' if lang=='ru' else 'Original mathematical source record'
    assert len(raw)<=500000,('oversized selected source',e['id'])
    caption='Локальный материал' if lang=='ru' else 'Local source record'
    generated[proof_cur]=header(proof_cur,lang,label,locales=False)+'<article class="manuscript"><div class="breadcrumb">'+link(proof_cur,cur,'← '+title)+'</div><h1>'+E(label)+'</h1><p>'+E(caption)+'</p><p class="source-note">SHA-256: '+E(pin['sha256'])+'</p><pre class="research-source-text">'+E(raw)+'</pre></article>'+footer(lang)
  generated[cur]=head+live.reader(history,lang,date,related,back,siblings,lambda tex:protect('$'+tex+'$'))+footer(lang)
# Keep a previously public research-note URL when its claim becomes an article.
# Private catalogue duplicates need no legacy page.
for lang in langs:
 for history in ALL_LIVE:
  e=history[-1]
  if not e.get('publication_result') or not any(x['visibility']=='published' for x in history):continue
  cur=live.route(lang,e['id']);slug=e['article'];target=lang if lang in work_langs(slug) else 'en'
  generated[cur]=header(cur,lang,e['text'].get(lang,e['text']['en'])['title'],locales=False)+'<article class="manuscript"><h1>'+E(e['text'].get(lang,e['text']['en'])['title'])+'</h1><p>'+E('Результат включён в статью.' if lang=='ru' else 'This result is included in the paper.')+'</p><p>'+link(cur,route(target,slug),titles[slug][target])+'</p></article>'+footer(lang)
# Preserve stable historical evidence URLs and exact original bytes.
for c in C.values():
 for historic_ref,names in c.get('historical_sources',{}).items():
  for name in names:evidence(c,historic_ref,name)
# Stable former topic routes: keep the original address as a navigation-only
# page; all scientific statements and canonical metadata belong to the target.
topic_alias_paths=[]
for slug,c in C.items():
 targets={r['path'].split('/')[1]:r for r in TOPIC_PAGES if r['work']==slug}
 for old,new in c.get('topic_aliases',{}).items():
  assert re.fullmatch(r'[a-z0-9]+(?:-[a-z0-9]+)*',old) and old not in targets and new in targets,(slug,old,new)
  cur=slug+'/'+old+'/index.html';target=targets[new];assert cur not in generated
  head=header(cur,'en',target['title'],slug,locales=False)
  head=head.replace('</head>','<link rel="canonical" href="'+E(target['url'])+'"></head>',1)
  generated[cur]=head+'<article class="manuscript"><div class="breadcrumb">'+link(cur,route('en',slug),titles[slug]['en'])+'</div><h1>'+E(target['title'])+'</h1><p>This former topic is now part of the current research question.</p><p>'+link(cur,target['path'],'Read the current result and proof')+'</p></article>'+footer('en')
  topic_alias_paths.append(cur)
write(D/'topics.json',json.dumps({'schema':'timur-automation/topic-index/v1','topics':TOPIC_PAGES},ensure_ascii=False,indent=2)+'\n')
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
  # The current catalogue keeps 57 previously published v4 evidence routes.
 # Keep a hard limit on transitive expansion; allow those retained routes.
 assert len(done)<360, ('unexpected evidence graph growth',len(done))
print('Generated page templates',len(generated),'source viewers',len(done),'math expressions',len(math),flush=True)
katex=V/'package/dist/katex.js'
js='const k=require(process.argv[1]);let s="";process.stdin.setEncoding("utf8");process.stdin.on("data",x=>s+=x);process.stdin.on("end",()=>{const out=JSON.parse(s).map(x=>{try{return {key:x.key,html:k.renderToString(x.tex,{displayMode:x.display,throwOnError:true,trust:false,strict:"ignore",output:"htmlAndMathml",maxExpand:1000})}}catch(e){return {key:x.key,error:String(e),tex:x.tex}}});console.log(JSON.stringify(out));});'
r=subprocess.run(['node','-e',js,str(katex)],input=json.dumps(math,ensure_ascii=False).encode('utf8'),capture_output=True,timeout=60,check=True)
results=json.loads(r.stdout);errors=[x for x in results if 'error' in x]
write(V/'math-render-errors.json',json.dumps(errors,ensure_ascii=False,indent=2))
if errors:raise ValueError(('KaTeX errors',len(errors),errors[:4]))
replacement={x['key']:x['html'] for x in results}
# Only remove obsolete generated research HTML in the explicitly private preview.
# A previous manifest is the deletion allowlist; never touch articles or raw evidence.
if args.research_progress and indexing=='preview_noindex' and (G/'portal-build-manifest.json').is_file():
 previous=rd(G/'portal-build-manifest.json')
 if previous.get('schema')=='academic-portal/1' and previous.get('discovery',{}).get('indexing')=='preview_noindex':
  for obsolete in set(previous['generated_pages'])-set(generated):
   if re.fullmatch(r'(?:(?:ru|es|ja|zh-Hans|zh-Hant)/)?research/[a-z0-9][a-z0-9-]{0,100}/(?:index|proof-source|note-source)\.html',obsolete):
    (D/obsolete).unlink(missing_ok=True)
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
  ET.SubElement(item,'{'+ns+'}lastmod').text=max([catalogue['updated'],*(v['rev'] for v in C.values())])
  for alternate in [*work_langs(slug),'x-default']:
   ET.SubElement(item,'{'+xhtml+'}link',{'rel':'alternate','hreflang':alternate,'href':puburl(route('en' if alternate=='x-default' else alternate,slug))})
for row in TOPIC_PAGES:
 item=ET.SubElement(urlset,'{'+ns+'}url')
 ET.SubElement(item,'{'+ns+'}loc').text=row['url']
 ET.SubElement(item,'{'+ns+'}lastmod').text=max([catalogue['updated'],*(v['rev'] for v in C.values())])
 for alternate in ('en','x-default'):ET.SubElement(item,'{'+xhtml+'}link',{'rel':'alternate','hreflang':alternate,'href':row['url']})
ET.indent(urlset,space='  ')
put(D/'sitemap.xml',ET.tostring(urlset,encoding='utf-8',xml_declaration=True)+b'\n')
write(D/'404.html',(G/'tools/portal-404.html').read_text(encoding='utf8'))
scholarly.artifacts(D,C,H,titles,site,author,ORCID,langs,route,write,put)
write(G/'portal-build-manifest.json',json.dumps({'schema':'academic-portal/1','sources':inputs,'reader_pages':reader_stats,'topic_pages':TOPIC_PAGES,'topic_alias_paths':sorted(topic_alias_paths),'generated_pages':sorted(generated),'math_count':len(math),'formula_render_errors':0,'pdf_pages':pdf_counts,'pdf_references':pdf_refs,'pdf_page_anchors':pdf_fragments,'unmapped_source_links':link_notes,'renderer':{'markdown_it':'4.0.0','katex':'0.16.22'},'discovery':{'sitemap_urls':len(urlset),'error_page':'404.html','indexing':indexing},'publication':'local_candidate'},ensure_ascii=False,indent=2)+'\n')
# The root README table is a projection of the same version identity, not a
# fourth manually maintained catalogue. Validate the real generated consumer.
site_index=rd(D/'research-index.json')
overview=integrity.overview_svg(site_index)
write(G/'assets/research-overview.svg',overview)
write(D/'research-overview.svg',overview)
write(D/'repository-index.md','# Publications and mathematical results\n\n'+integrity.catalogue_table(catalogue,site_index)+'\n\n'+integrity.repository_summaries(site_index)+'\n')
write(D/'repository-references.md','# Current publication citations\n\n'+integrity.reference_table(catalogue,site_index)+'\n')
for name,table in [('README.md',integrity.catalogue_table(catalogue,site_index)),('RESEARCH-INDEX.md',integrity.reference_table(catalogue,site_index))]:
 text=integrity.replace_table((G/name).read_text(encoding='utf8'),table)
 if name=='README.md':text=integrity.replace_block(text,'current-summaries',integrity.repository_summaries(site_index))
 write(G/name,text)
print('CROSS-SURFACE',json.dumps(integrity.run(G)),flush=True)
print('BUILT',len(generated),'HTML pages;',len(math),'formulas; exact PDFs',flush=True)
