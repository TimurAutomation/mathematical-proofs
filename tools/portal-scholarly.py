"""Metadata adapter for exact versioned manuscript sources. No publication side effects."""
import re
from html import escape
from datetime import datetime
from pathlib import Path
from xml.etree import ElementTree as ET
import json,importlib
discovery=importlib.import_module('portal-discovery')
SOURCE={
 'M10':{'en':'article.tex','ru':'translations/article.ru.tex'},
 'M11':{'en':'publication/unified/article.tex','ru':'publication/ru/article.ru.tex'},
 'M7':{'en':'paper.tex'}
}
MSC={'M10':['05B20','15B33','15B36'],'M11':['05C69','05C30','05C85'],'M7':[]}
LABELS={
 'en':('Manuscript abstract','Statement guide','References','Original bibliography (English)','Research updates','Machine-readable research index','Overview'),
 'ru':('Аннотация рукописи','Навигатор по утверждениям','Литература','Оригинальная библиография (английский)','Обновления исследований','Машиночитаемый каталог','Обзор'),
 'es':('Resumen del manuscrito','Guía de enunciados','Referencias','Bibliografía original (inglés)','Actualizaciones','Índice de investigación legible por máquina','Resumen informativo'),
 'ja':('原稿の概要','命題ガイド','参考文献','原文の参考文献（英語）','研究の更新','機械可読の研究索引','研究の紹介'),
 'zh-Hans':('原稿摘要','命题指南','参考文献','原文参考文献（英语）','研究更新','机器可读研究索引','研究概述'),
 'zh-Hant':('原稿摘要','命題指南','參考文獻','原文參考文獻（英語）','研究更新','機器可讀研究索引','研究概述')
}
def abstract_md(raw,w,lang):
 if re.search(r'\\begin\{abstract\}',raw):
  m=re.search(r'\\begin\{abstract\}(.*?)\\end\{abstract\}',raw,re.S)
 else:
  marker='Abstract' if lang=='en' else 'Аннотация'
  m=re.search(re.escape(r'\bfseries '+marker+r'}\par\smallskip\noindent')+r'(.*?)\\par(?:\\smallskip(?:\\par)?)?\\endgroup\\smallskip',raw,re.S)
  if not m:
   # FULL title-page style: one explicitly labelled item, bounded by its list.
   label=re.escape(r'\textbf{'+marker+r'}\par\smallskip')
   m=re.search(r'(?m)^\s*\\item\s+\\fontsize\{[0-9.]+\}\{[0-9.]+\}\\selectfont\s+'+label+r'\s*(.*?)^\\end\{list\}\s*$',raw,re.S)
 assert m,(w,lang,'abstract')
 body=m[1].replace("\r\n", "\n").replace("\r", "\n").strip()
 # A source typography command is not part of the scholarly abstract.
 body=re.sub(r'\A\\fontsize\{[0-9.]+\}\{[0-9.]+\}\s*\\selectfont\s*','',body)
 assert not re.search(r'\\(?:fontsize|selectfont)\b',body),(w,lang,'unexpected typography in abstract')
 for macro,value in re.findall(r'\\newcommand\{\\([A-Za-z]+)\}\{(\\frac\{\d+\}\{\d+\})\}',raw):
  body=re.sub(r'\\'+macro+r'(?![A-Za-z])',lambda _:value,body)
 body=re.sub(r'\\par\s*', '\n\n',body)
 body=re.sub(r'\\F(?![A-Za-z])',lambda _:r'\mathbb{F}_3',body)
 body=body.replace(r'\ceil{3n/2}',r'\lceil 3n/2\rceil').replace(r'\ceil{\frac{4n}{3}}',r'\left\lceil\frac{4n}{3}\right\rceil')
 body=re.sub(r'\\\[(.*?)\\\]',lambda m:'\n\n$$'+m[1].strip()+'$$\n\n',body,flags=re.S)
 body=re.sub(r'\\\((.*?)\\\)',lambda m:'$'+m[1]+'$',body,flags=re.S)
 assert not re.search(r'\\(?:F|ceil|par|begin|end)\b',body)
 return body
def refs(raw,expected_count=None):
 body=raw.split(r'\begin{thebibliography}',1)[1].split(r'\end{thebibliography}',1)[0]
 items=re.split(r'\\bibitem\{([^}]+)\}\s*',body)[1:]
 out=[]
 for k,s in zip(items[::2],items[1::2]):
  s=s.strip()
  urls=re.findall(r'\\(?:href|url)\{(https?://[^}]+)\}',s)
  # Retain exact original TeX and links. Readable rendering is a limited
  # normalization of explicitly known bibliography syntax, not new citations.
  t=re.sub(r'\\href\{[^}]+\}\{\\underline\{([^}]+)\}\}',lambda m:m[1] if m[1]=='A291775' or m[1].startswith('Article ') else '',s)
  t=re.sub(r'\\url\{[^}]+\}', '',t)
  # Strip only standalone navigation captions, not substantive citation text.
  t=re.sub(r'\\href\{[^}]+\}\{([^{}]+)\}',lambda m:'' if re.fullmatch(r'(?:DOI|Source(?: \d+)?|Versioned source|Original source|Answer \d+|arXiv:\S+)',m[1],re.I) else m[1],t)
  t=t.replace(r"\'c",'ć').replace(r'\times','×').replace(r'\{','{').replace(r'\}','}').replace(r'\&','&')
  t=re.sub(r'\\(?:emph|textbf)\{([^{}]+)\}',r'\1',t)
  for a,b in [(r'\"O','Ö'),(r'\"o','ö'),(r'\"u','ü'),(r'\"a','ä'),(r'\c{c}','ç'),(r"\'e",'é'),(r"\'i",'í'),(r"\'n",'ń'),(r'{\aa}','å'),(r'\aa','å'),(r'\#','#'),(r'\(',' '),(r'\)',' ')]:
   t=t.replace(a,b)
  t=t.replace(r'\H{o}','ő').replace(r'\H{O}','Ő')
  t=t.replace(r'\le\ell','≤ℓ')
  # Render TeX acute-accented Latin letters without altering source citations.
  import unicodedata
  t=re.sub(r"\\'(?:\{([A-Za-z])\}|([A-Za-z]))",lambda m:unicodedata.normalize('NFC',(m[1] or m[2])+'\u0301'),t)
  t=re.sub(r'\\v\s*\{([A-Za-z])\}',lambda m:unicodedata.normalize('NFC',m[1]+'\u030c'),t)
  t=re.sub(r'\s+',' ',t).replace('--','–').strip()
  t=re.sub(r'\s+([,.;])',r'\1',t)
  t=re.sub(r'\.{2,}$','.',t)
  t=re.sub(r'\.\s*;\s*\.','.',t)
  t=re.sub(r'[;,\s.]+$','',t)+'.'
  assert '\\' not in t,(k,t)
  out.append({'key':k,'text':t,'urls':urls,'source_tex':s})
 assert len(out)==expected_count if expected_count is not None else len(out) in (5,9)
 return out
def reference_entries(raw,c,expected_count=None):
 """Bind supplemental public source links by exact bibliography key.
 A print-only entry is valid only with an explicit reason; never invent URLs."""
 from urllib.parse import urlsplit
 rows=refs(raw,expected_count)
 extra=c.get('reference_sources',{}); print_only=c.get('reference_print_only',{})
 keys={x['key'] for x in rows}
 assert set(extra)<=keys and set(print_only)<=keys and not set(extra)&set(print_only),'unknown or conflicting reference key'
 for x in rows:
  k=x['key']
  if k in extra:
   links=extra[k]
   assert isinstance(links,list) and links and all(isinstance(u,str) and urlsplit(u).scheme=='https' and urlsplit(u).netloc for u in links),(k,'invalid reference URL')
   x['urls']=list(dict.fromkeys(x['urls']+links))
  if k in print_only:
   assert not x['urls'] and isinstance(print_only[k],str) and print_only[k].strip(),(k,'print-only reason required')
   x['print_only_reason']=print_only[k]
  assert x['urls'] or x.get('print_only_reason'),(k,'missing source; provide verified URL or explicit print-only reason')
 return rows
def reference_label(url,i,total):
 from urllib.parse import urlsplit
 host=urlsplit(url).hostname or ''
 if host=='doi.org' or host.endswith('.doi.org'):return 'DOI'
 if host=='arxiv.org':return 'arXiv'
 if host=='mathoverflow.net':return 'MathOverflow'
 if host=='github.com':return 'GitHub'
 if urlsplit(url).path.lower().endswith('.pdf'):return 'PDF'
 return 'Source' if total==1 else 'Source '+str(i+1)
def keywords(raw):
 """Accept the published semicolon list and the canonical comma-separated SHORT list."""
 k=re.search(r'\\textbf\{(?:Keywords[.:]|Ключевые слова[.:])\}\s*([^\n\\]+?)\.\s*(?:\\par|\\\\\s*\\textbf\{MSC2020[.:]\})',raw)
 if not k:return None
 words=[x.strip() for x in re.split(r';|,(?=\s)' if re.search(r'\\begin\{abstract\}|\\footnotetext\{\\textbf\{Keywords[.:]\}',raw) else r';',k[1])]
 assert all(0<len(x)<110 and '\\' not in x for x in words)
 return words
def load(c,text):
 w=c['w'];out={'abstracts':{},'sources':{},'keywords':{},'msc':c.get('msc',MSC[w])}
 for lang,n in SOURCE[w].items():
  raw=text(c,c['ref'],n)
  out['sources'][lang]={'path':n,'commit':c['ref']}
  out['abstracts'][lang]=abstract_md(raw,w,lang)
  words=keywords(raw)
  if words:out['keywords'][lang]=words
  assert bool(words)==(not discovery.legacy_density(c) or bool(c.get('m7_reader'))),(w,lang,'keywords')
  if lang=='en':out['references']=reference_entries(raw,c,c.get('reference_count'))
 return out
def citation_markup(meta,lang,link,cur):
 l=LABELS[lang]
 return '<h3>'+escape(l[2])+'</h3><p class="source-note">'+escape(l[3])+'</p><ol class="resource-list scholarly-references" lang="en">'+''.join('<li>'+escape(x['text'])+(' · '+' · '.join(link(cur,u,reference_label(u,i,len(x['urls']))) for i,u in enumerate(x['urls'])) if x['urls'] else ' · <span class="print-reference">'+escape(x['print_only_reason'])+'</span>')+'</li>' for x in meta['references'])+'</ol>'
def publication_kind(c):
 """Native classification if explicitly recorded; preserve legacy preprint default."""
 resource=(c.get('registration') or {}).get('resource_type','publication-preprint')
 if resource not in ('publication-preprint','publication'):raise ValueError('Unsupported native research publication type')
 return 'publication' if resource=='publication' else 'preprint'

def bind_registration(c,d,row):
 """Reject a wrong or unregistered DOI even if another edition has similar files."""
 if (d.get('doi'),d.get('version'),d.get('release_url'),d.get('state'))!=(c.get('doi'),c['version'],c['release'],'findable'):
  raise ValueError('Registration identity mismatch')
 if row.get('doi_status')!='registered_findable' or row.get('doi_registered_utc')!=d.get('registered_utc') or not d.get('registered_utc'):
  raise ValueError('Registration not confirmed')
 if row.get('doi')!=d['doi'] or row.get('concept_doi')!=d.get('concept_doi') or d.get('concept_doi')==d['doi'] or d.get('doi_url')!='https://doi.org/'+d['doi']:
  raise ValueError('Version/concept DOI mismatch')
 def assets(xs):
  if len({x['name'] for x in xs})!=len(xs) or not xs:raise ValueError('Ambiguous asset list')
  return {x['name']:(x['size'],x['sha256']) for x in xs}
 if assets(row['assets'])!=assets(d['assets']):raise ValueError('Registration asset identity mismatch')
 publication_kind({'registration':d})
 return d

def remaining_reader_context(overview,original):
 """Remove only a verbatim manuscript abstract repeated at the start of the reader."""
 if not original:return overview
 tokens=original.split()
 if not tokens:return overview
 m=re.match(r'\s*'+r'\s+'.join(re.escape(t) for t in tokens)+r'(?=\s|$)',overview)
 return overview[m.end():].lstrip() if m else overview

def work_record(c,titles,site,author,orcid):
 m=c['scholarly'];slug=c['slug'];url=site+slug+'/';pdf=site+slug+'/'+discovery.article_pdf(c)
 # A reserved DOI is never emitted as a registered citation identifier.
 a={'@id':url+'#work','@type':'ScholarlyArticle','name':titles[slug]['en'],'headline':titles[slug]['en'],'author':{'@id':'https://orcid.org/'+orcid,'@type':'Person','name':author,'sameAs':'https://orcid.org/'+orcid},'url':url,'datePublished':c['public'],'dateModified':c['rev'],'version':c['version'],'abstract':m['abstracts']['en'],'inLanguage':'en','isAccessibleForFree':True,'license':discovery.CC,'usageInfo':url+'#rights','encoding':{'@type':'MediaObject','contentUrl':pdf,'encodingFormat':'application/pdf'},'citation':[{'@type':'CreativeWork','name':x['text'],**({'url':x['urls'][0]} if x['urls'] else {})} for x in m['references']]}
 if c.get('registration'):
  d=c['registration'];a['identifier']={'@type':'PropertyValue','propertyID':'DOI','value':d['doi']};a['sameAs']=[d['doi_url'],d['release_url']]
 if m['keywords'].get('en'):a['keywords']=m['keywords']['en']
 if m['msc']:a['about']=[{'@type':'DefinedTerm','name':'MSC 2020 '+x,'termCode':x,'inDefinedTermSet':'https://msc2020.org/'} for x in m['msc']]
 return a
def first_work_time(c,history):
 """Choose the first public work timestamp without confusing it with GitHub release time."""
 slug=c['slug']; public=c['public']; registration=c.get('registration') or {}
 matches=[r['published_at'] for r in history if r['published_at'][:10]==public and (slug!='domination' or r['tag']=='v3')]
 if 'archive_published_at' not in registration:
  if not matches:raise ValueError('No verified timestamp for the first publication: '+slug)
  return min(matches)
 archive=registration['archive_published_at']
 if (registration.get('state'),registration.get('resource_type'))!=('findable','publication'):
  raise ValueError('Archive-first timestamp requires a findable Publication: '+slug)
 if not isinstance(archive,str) or not re.fullmatch(r'\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{1,6})?(?:Z|\+00:00)',archive) or archive[:10]!=public:
  raise ValueError('Archive-first timestamp must be exact UTC on the first-publication date: '+slug)
 def timestamp(value):return datetime.fromisoformat(value.replace('Z','+00:00'))
 if not history or any(timestamp(archive)>timestamp(r['published_at']) for r in history):
  raise ValueError('Archive-first timestamp precedes no first GitHub release: '+slug)
 return archive

def artifacts(D,C,H,titles,site,author,orcid,langs,route,write,put):
 def release_time(c,tag):return next(r['published_at'] for r in H[c['slug']] if r['tag']==tag)
 records=[]
 for slug,c in C.items():
  m=c['scholarly'];record=work_record(c,titles,site,author,orcid)
  records.append({'id':slug,'work':record,'status':publication_kind(c),'manuscript_date':c['first'],'release_published_at':release_time(c,c['tag']),'first_release_published_at':min(v['published_at'] for v in H[slug]),'first_work_published_at':first_work_time(c,H[slug]),'version':c['version'],'doi':{'value':c['registration']['doi'],'status':'registered_findable','registered_utc':c['registration']['registered_utc'],'concept_doi':c['registration']['concept_doi'],'url':c['registration']['doi_url']} if c.get('registration') else None,'abstracts':m['abstracts'],'abstract_format':'markdown with TeX math','abstract_sources':m['sources'],'keywords':m['keywords'],'msc2020':m['msc'],'references':m['references'],'reader_pages':{l:site+route(l,slug).removesuffix('index.html') for l in c.get('languages',langs)},'repository':c['url'],'release':c['release'],'pdfs':[{'url':site+slug+'/'+a['name'],'sha256':a['sha256'],'bytes':a['size'],'language':'ru' if '.ru.' in a['name'] else 'en','role':discovery.pdf_role(a['name'])} for a in c['assets'] if a['name'].endswith('.pdf')]})
 records.sort(key=lambda r:r['work']['datePublished'],reverse=True)
 for r in records:
  c=C[r['id']];r['discovery']=c['discovery'];discovery.metadata(c,r['work'],site,orcid,D,write)
 index={'schema':'https://schema.org/ScholarlyArticle','site':site,'title':'Timur Automation','works':records,'note':'Scholarly works, with available readers and current exact PDF identities. Registered version DOIs identify the matching published manuscript. Earlier release-family dates are distinct from the current manuscript revision.'}
 write(D/'research-index.json',json.dumps(index,ensure_ascii=False,indent=2)+'\n')
 # Atom uses one entry per research work, stable ID across revisions.
 ns='http://www.w3.org/2005/Atom';ET.register_namespace('',ns)
 def el(parent,name,value=None,**attrs):
  q=ET.SubElement(parent,'{'+ns+'}'+name,attrs);q.text=value;return q
 root=ET.Element('{'+ns+'}feed');el(root,'id',site);el(root,'title','Timur Automation — research updates');el(root,'updated',max(max(r['release_published_at'],(r['doi'] or {}).get('registered_utc','')) for r in records))
 el(root,'link',href=site);el(root,'link',href=site+'atom.xml',rel='self',type='application/atom+xml')
 au=el(root,'author');el(au,'name',author);el(au,'uri','https://orcid.org/'+orcid)
 for r in sorted(records,key=lambda r:r['work']['dateModified'],reverse=True):
  w=r['work'];entry=el(root,'entry');el(entry,'id',w['@id']);el(entry,'title',w['name']);el(entry,'published',r['first_work_published_at']);el(entry,'updated',max(r['release_published_at'],(r['doi'] or {}).get('registered_utc','')));el(entry,'link',href=w['url']);el(entry,'summary',r['abstracts']['en']);el(entry,'category',term=r['status'])
 ET.indent(root,space='  ');put(D/'atom.xml',ET.tostring(root,encoding='utf-8',xml_declaration=True)+b'\n')
 discovery.llms(D,records,site,write)
