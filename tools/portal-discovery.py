"""Static discovery projections; no tracking, network actions or publication."""
import hashlib,json,posixpath,re,importlib
from html import escape
from pathlib import PurePosixPath
from urllib.parse import urlsplit,unquote,quote
CC='https://creativecommons.org/licenses/by/4.0/'

def compact_heading(number,title):
 """Keep result anchors indexed independently of the visible manuscript numbering."""
 positional=re.fullmatch(r'(\d+)\.\s*(.*)',title,re.S)
 if positional:
  assert number==positional[1],(number,title)
  title=positional[2]
 # A Markdown position can wrap a numbered scientific title, e.g.
 # "3. Theorem 3 — ..."; the latter is the citation label to display.
 if re.fullmatch(r'(?:Theorem|Corollary|Lemma|Proposition) \d+ — .+',title,re.S):
  return '<span class="result-title">'+title+'</span>'
 assert positional,(number,title)
 return '<span class="result-number">'+escape(number)+'</span><span class="result-title">'+title+'</span>'

ARTICLE_RESEARCH_NOTES={
 'en':'Ongoing research notes',
 'ru':'Текущие исследовательские заметки',
 'es':'Notas de investigación en curso',
 'ja':'進行中の研究ノート',
 'zh-Hans':'进行中的研究笔记',
 'zh-Hant':'進行中的研究筆記',
}

def legacy_density(c):
 return c['w']=='M7' and c.get('reader_format','density-table')=='density-table'
def theorem_reader(c):
 return bool(c.get('english_only') or c.get('reader_format')=='theorem-markdown')
def reader_sections(c,lang,raw):
 """Extract the approved result section without rewriting the pinned reader."""
 slug=c['slug'];headings=list(re.finditer(r'^## (.+)$',raw,re.M));theorems=theorem_reader(c)
 if 'reader_abstract' in c:
  if c['reader_abstract']!='lead_or_summary' or not c.get('english_only') or lang!='en':
   raise ValueError('Unsupported released reader front matter: '+slug)
  if c.get('reader_section')!='Main results' or not headings:
   raise ValueError('Explicit Main results required for released reader: '+slug)
  sections=[h[1].strip() for h in headings]
  if sections.count('Main results')!=1:
   raise ValueError('Missing or ambiguous Main results: '+slug)
  result=sections.index('Main results')
  if sections[:result] not in ([],['Keywords']) or 'Abstract' in sections or not raw.startswith('# '):
   raise ValueError('Unexpected front matter in released reader: '+slug)
  title_end=raw.find('\n')
  if title_end<0 or title_end>=headings[0].start():
   raise ValueError('Missing released reader title: '+slug)
  abstract=raw[title_end:headings[0].start()].strip()
  if not abstract:abstract=c.get('summary')
  if not isinstance(abstract,str) or not abstract.strip():
   raise ValueError('No published lead or reviewed reader summary: '+slug)
 else:
  assert (len(headings)>=2 if theorems else len(headings)==2),(slug,lang)
  result=1
  if theorems:
   assert headings[0][1].strip()=='Abstract'
   if c.get('reader_section'):
    matches=[i for i,m in enumerate(headings) if m[1].strip()==c['reader_section']]
    assert len(matches)==1 and matches[0]>0,(slug,'ambiguous scientific reader section')
    result=matches[0]
   else:assert headings[1][1].strip() in ('Main results','Statements and scope')
  abstract=raw[headings[0].end():headings[result].start()].strip()
 end=headings[result+1].start() if theorems and len(headings)>result+1 else len(raw)
 statements=raw[headings[result].end():end].strip()
 if 'reader_abstract' in c and not statements:raise ValueError('Empty Main results in released reader: '+slug)
 return abstract,statements

def article_pdf(c,lang='en'):
 names=list(c['pdfs'].values());localized='Article.'+lang+'.pdf'
 if 'primary_pdf' in c:
  name=c['primary_pdf']
  if not c.get('english_only') or lang!='en' or not isinstance(name,str) or not re.fullmatch(r'[A-Za-z0-9._-]+[.]pdf',name) or names.count(name)!=1 or pdf_role(name)!='article':
   raise ValueError('Invalid explicit primary PDF identity: '+str(name))
  return name
 if localized in names:return localized
 for name in ('Article.en.pdf','paper.pdf'):
  if name in names:return name
 raise ValueError('Missing canonical article PDF: '+str(names))
def pdf_role(name):
 """Classify a public manuscript asset consistently across discovery surfaces."""
 return 'supplement' if name.startswith(('Supplement','Technical-Supplement','Proof-Supplement')) else 'article'
def density_rows(raw):
 """Exact, ordered mathematical rows from a pinned README; validate rather than guess."""
 from fractions import Fraction
 lines=raw.splitlines()
 headers=[i for i,line in enumerate(lines) if re.fullmatch(r'\|\s*Grid\s*\|\s*Lower bound\s*\|\s*Upper bound\s*\|(?:\s*Mathematical conclusion\s*\|)?',line)]
 assert len(headers)==1,'missing or ambiguous density table'
 start=headers[0];cols=len(lines[start].split('|'))-2
 assert re.fullmatch(r'\|(?:\s*:?-+:?\s*\|){'+str(cols)+r'}',lines[start+1]),'invalid table divider'
 out=[]
 for row in lines[start+2:]:
  if not row.startswith('|'):break
  parts=[x.strip() for x in row.strip('|').split('|')]
  assert len(parts)==cols and re.fullmatch(r'\d+/[1-9]\d*',parts[1]) and re.fullmatch(r'\d+/[1-9]\d*',parts[2]),('bad exact bound row',row)
  lo,hi=map(Fraction,parts[1:3]);assert 0<lo<=hi<=1,('invalid density interval',row)
  label=parts[0];m=re.fullmatch(r'\[([^\]]+)\]\(([^)]+)\)',label)
  name=m[1] if m else label;proof=m[2] if m else None
  if proof:assert not urlsplit(proof).scheme and not proof.startswith('/') and '..' not in PurePosixPath(proof).parts
  if cols==4:
   assert parts[3] in ('Exact density','Improved interval') and (parts[3]=='Exact density')==(lo==hi),('inconsistent conclusion',row)
  out.append({'name':name,'lower':parts[1],'upper':parts[2],'exact':lo==hi,'proof':proof,'source_markdown':row})
 assert out and len({x['name'] for x in out})==len(out),'missing or duplicated density result'
 return out
def density_label(item,t):
 # Localized labels are presentation data, never positional scientific values.
 # Bind recognized geometry names to their established translations; an
 # unrecognized new source label remains in its exact original language.
 keys=('rhombitrihexagonal','snub-square','truncated trihexagonal','hexagonal')
 key=re.sub(r'\s+\([^)]*\)$','',item['name']).casefold()
 return t['grids'][keys.index(key)] if key in keys else item['name']
def bind_density_reader(c,raw):
 rows=density_rows(raw)
 expected=c.get('m7_density_bounds')
 if expected is not None:assert [list((x['lower'],x['upper'])) for x in rows]==[list(x) for x in expected],'reviewed density pins differ from source'
 assert len(rows)==c.get('statement_count',4),'density row count changed'
 c['density_rows']=rows
 return rows
def m7_copy(c,lang,key,legacy):
 # Legacy editorial text is valid only for the historical release. Any new
 # density-table edition requires explicit reviewed version-specific copy.
 if c['w']!='M7' or c['tag']=='v1.0.0' and not c.get('m7_reader'):return legacy
 v=c['m7_reader'];return v.get(lang,v['en'])[key]

LABELS={
 'en':('Machine-readable materials','Research summaries and statements','Original manuscript source','Metadata'),
 'ru':('Машиночитаемые материалы','Аннотации и утверждения','Оригинальный исходник рукописи','Метаданные'),
 'es':('Materiales legibles por máquina','Resúmenes y enunciados','Fuente original del manuscrito','Metadatos'),
 'ja':('機械可読資料','概要と命題','原稿のソース','メタデータ'),
 'zh-Hans':('机器可读资料','摘要与命题','原稿源文件','元数据'),
 'zh-Hant':('機器可讀資料','摘要與命題','原稿源文件','元資料')}
def sha(b):return hashlib.sha256(b).hexdigest()
def js(v):return json.dumps(v,ensure_ascii=False,indent=2)+'\n'
def reader_name(lang):return 'article.md' if lang=='en' else 'reader.'+lang+'.md'
def full_source_names(c):
 rows=[('en','article',c['manuscript_source'])] if theorem_reader(c) else [('en','article','paper.tex')] if legacy_density(c) else [('en','article','article.tex'),('ru','article','translations/article.ru.tex'),('en','supplement','supplement.tex'),('ru','supplement','translations/supplement.ru.tex')] if c['w']=='M10' else [('en','article','publication/unified/article.tex'),('ru','article','publication/ru/article.ru.tex')]
 if c.get('supplement_source'):rows.append(('en','supplement',c['supplement_source']))
 return [(l,k,n,(c['supplement_source'] if k=='supplement' and c.get('supplement_source') else 'paper.tex' if legacy_density(c) else ('Supplement' if k=='supplement' else 'Article')+'.'+l+'.tex')) for l,k,n in rows]
def reader_links(s,c):
 # Presentation-only enrichment of exact prior-source phrases. Raw statement
 # hashes remain pinned to the immutable release. Destinations must be in the
 # selected manuscript bibliography, not arbitrary catalogue links.
 mapping=c.get('reader_reference_links',{})
 if not mapping:return s
 known={u for r in c['scholarly']['references'] for u in r['urls']}
 for text,link in mapping.items():
  assert text and link in known,(c['slug'],text,link)
 def line(m):
  body=m[0]
  for text,link in sorted(mapping.items(),key=lambda x:-len(x[0])):
   body=re.sub(r'(?<![\w\[])'+re.escape(text)+r'(?![\w\]])',lambda _: '['+text+']('+link+')',body)
  return body
 return re.sub(r'(?m)^\*\*Earlier bounds\.\*\*[^\n]*',line,s)
def reader_language_note(lang):
 return {'en':'Statements below are in English.','ru':'Ниже приведены утверждения на английском языке.','es':'Los enunciados siguientes están en inglés.','ja':'以下の命題は英語です。','zh-Hans':'以下定理以英语呈现。','zh-Hant':'以下定理以英語呈現。'}[lang]
def safe_links(s,c,name,lang,site):
 # Only link destinations change; preserve all mathematical prose and formulas.
 def repl(m):
  u=m[1];v=urlsplit(u)
  if v.scheme:
   if v.netloc=='doi.org' and v.path.strip('/') in (c.get('doi'),c.get('reserved_doi')):return ']('+(c['registration']['doi_url'] if c.get('registration') else site+c['slug']+'/#citation')+')'
   return m[0]
  if u.startswith('#'):return ']('+site+(lang+'/' if lang!='en' else '')+c['slug']+'/'+u+')'
  n=posixpath.normpath(posixpath.join(posixpath.dirname(name),unquote(v.path)))
  assert not n.startswith('../') and not n.startswith('/'),(name,u)
  fragment='#'+v.fragment if v.fragment else ''
  if n in c['pdfs']:target=site+c['slug']+'/'+c['pdfs'][n]
  elif re.search(r'README\.(en|ru|es|ja|zh-Hans|zh-Hant)\.md$',n):
   l=re.search(r'README\.(en|ru|es|ja|zh-Hans|zh-Hant)\.md$',n)[1];target=site+c['slug']+'/'+reader_name(l)
  else:target=c['url']+'/blob/'+c['ref']+'/'+quote(n,safe='/')
  return ']('+target+fragment+')'
 return re.sub(r'\]\(([^)\s]+)\)',repl,s)
def source_url(c,n):return c['url']+'/blob/'+c['ref']+'/'+quote(n,safe='/')
def entry(c,site,name,kind,language,typ,**extra):
 return {'url':site+c['slug']+'/'+name,'role':kind,'language':language,'media_type':typ,**extra}
def version_identity(c,landing):
 return landing+'#version-'+quote(c['tag'],safe='')+'-'+c['ref']
def statement_headings(raw):
 """Return stable ordinal, exact published title and source spans.
 Preserve named theorem/corollary numbers even when intervening lemmas are omitted.
 Legacy numbered headings remain byte-equivalent in projected statement titles.
 """
 old=list(re.finditer(r'^### (\d+)\.\s+(.+)$',raw,re.M))
 named=list(re.finditer(r'^### ((?:Theorem|Corollary|Lemma|Proposition) (\d+) — .+)$',raw,re.M))
 assert not (old and named),'mixed statement heading conventions'
 if old:
  assert [int(m[1]) for m in old]==list(range(1,len(old)+1))
  return [(i,m[2],m.start(),m.end()) for i,m in enumerate(old,1)]
 assert named and len({int(m[2]) for m in named})==len(named),'ambiguous named statements'
 assert [int(m[2]) for m in named]==sorted(int(m[2]) for m in named)
 return [(i,m[1],m.start(),m.end()) for i,m in enumerate(named,1)]
def reader_editorial_text(text):
 # Only exact, reviewed reader-facing boilerplate from existing editions.
 # Original tagged PDF/TeX, source-bound abstracts, theorem statements and
 # reproducibility records remain byte-exact. No generic regex deletion.
 if text is None:return None
 changes=(
  (' A kernel-verified formalization is not claimed.',''),
  ('a result for the smaller widths or residue zero, or kernel-level formalization.','or a result for the smaller widths or residue zero.'),
  (' No complete formal machine verification or independent human peer review is claimed.',''),
  (' Complete formal machine verification and independent human peer review are not claimed.',''),
  (' No kernel-level formalization or independent human peer review is claimed.',''),
  (' No kernel-level formalization or independent peer review is claimed.',''),
  (' Independent human peer review is not established.',''),
  (' The paper does not claim complete formal machine verification.',''),
  (' No end-to-end formal machine verification of this article is claimed.',''),
  (' No new formal verification or human peer review is claimed.',''),
  ('; formal verification is not independent human peer review.','.'),
  (' Formal verification does not establish independent human peer review.',''),
  ('; no new end-to-end formal verification or independent human peer review is asserted.','.'),
  (' No new full formal run or independent human peer review is asserted.',''),
  (' No new end-to-end formal verification or independent peer review is asserted.',''),
  (' The accepted formal and independent comparator checks are distinct from human peer review.',''),
 )
 for a,b in changes:text=text.replace(a,b)
 return text

def prepare(c,site,author,orcid,langs,reader,titles,L,route,get,write,put,D,inputs):
 slug=c['slug'];landing=site+slug+'/';work=landing+'#work';version=version_identity(c,landing)
 scholarly=importlib.import_module('portal-scholarly')
 assets=[]
 for l,k,n,filename in full_source_names(c):
  b=get(c,c['ref'],n)
  assert not re.search(rb'(?i)C:[\\/](?:OptimaV2|Users)|Optima-LocalArchives|gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{40,}|-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----',b),n
  put(D/slug/filename,b)
  assets.append(entry(c,site,filename,k+'_source',l,'application/x-tex',sha256=sha(b),bytes=len(b),source_commit=c['ref'],source_path=n,license=CC))
 for a in c['assets']:
  if not a['name'].endswith('.pdf'):continue
  assets.append(entry(c,site,a['name'],pdf_role(a['name']),'ru' if '.ru.' in a['name'] else 'en','application/pdf',sha256=a['sha256'],bytes=a['size'],license=CC))
 statements=[];readers=[]
 for lang in langs:
  page=site+route(lang,slug).removesuffix('index.html');title=titles[slug][lang];filename=reader_name(lang)
  original=c['scholarly']['abstracts'].get(lang);display_abstract=reader_editorial_text(original)
  scope=('editorial_summary_of_original_abstract' if display_abstract!=original else 'original_manuscript_abstract') if original else 'localized_overview'
  if legacy_density(c):
   name='README.md';raw=get(c,c['ref'],name).decode('utf-8-sig')
   rows_data=c['density_rows'];assert rows_data==density_rows(raw)
   overview=m7_copy(c,lang,'summary',L[lang]['m7'])+'\n\n'+m7_copy(c,lang,'note',L[lang]['m7note'])
   header='| '+L[lang]['grid']+' | '+L[lang]['lower']+' | '+L[lang]['upper']+' |\n|---|---:|---:|'
   rows=[];body=[]
   for i,item in enumerate(rows_data,1):
    lo,hi=item['lower'],item['upper'];label=density_label(item,L[lang]);row='| '+label+' | '+lo+' | '+hi+' |';rows.append(row)
    body.append({'number':i,'kind':'density_bound','title':label,'lower_bound':lo,'upper_bound':hi,'exact':item['exact'],'source_markdown':item['source_markdown'],'localized_markdown':row,'localization_source':'portal-locales.json',**({'proof_path':item['proof']} if item['proof'] else {})})
   results=header+'\n'+'\n'.join(rows)+'\n\n'+m7_copy(c,lang,'scope',L[lang]['m7scope'])
  else:
   name,overview,raw=reader[(slug,lang)]
   if c.get('reader_format')=='theorem-markdown' and lang!='en':overview=m7_copy(c,lang,'summary',L[lang]['m7'])+'\n\n'+m7_copy(c,lang,'note',L[lang]['m7note'])+'\n\n'+reader_language_note(lang)
   matches=statement_headings(raw);assert len(matches)==c.get('statement_count',12 if c['w']=='M10' else 11)
   body=[]
   for i,(number,title,start,end) in enumerate(matches):
    b=raw[end:matches[i+1][2] if i+1<len(matches) else len(raw)].strip()
    body.append({'number':number,'kind':'statement','title':title,'source_markdown':b})
   results=safe_links(raw,c,name,lang,site)
  source_hash=inputs['/'.join((c['w'],c['ref'],name))]['sha256']
  for b in body:
   n=b['number'];b.update(id=version+'-result-'+str(n),reader_url=page+'#result-'+str(n),language=lang,source_commit=c['ref'],source_path=name,source_sha256=source_hash)
   if c.get('tex_reader'):b['projection']='Deterministic statement projection from the exact published LaTeX; original manuscript is authoritative.'
   b['markdown']=safe_links(b.get('localized_markdown',b['source_markdown']),c,name,lang,site)
   statements.append(b)
  # Machine reading is explicitly the statement reader, not converted full proofs.
  lead=['# '+title,'','> '+LABELS[lang][1]+' · '+c['version']+' · '+lang,'> Canonical research work: '+landing,'> Source commit: '+c['ref'],'> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.','','Author: '+author+' · https://orcid.org/'+orcid,'','[Original reader source]('+source_url(c,name)+')','']
  if original:
   lead+=['## '+scholarly.LABELS[lang][6 if display_abstract!=original else 0],'',display_abstract,'']
   overview=scholarly.remaining_reader_context(overview,original)
  overview=reader_editorial_text(overview)
  if overview.strip():lead+=['## '+(scholarly.LABELS[lang][1] if original else L[lang]['abstract']),'',safe_links(overview,c,name,lang,site),'']
  lead+=['## '+L[lang]['results'],'',results,'','## Original manuscript / evidence','']
  for a in assets:lead.append('- ['+a['role']+' · '+a['language']+']('+a['url']+')')
  lead+=['- [Exact release]('+c['release']+')','- [Verification]('+page+'#verification)','','## References (original bibliography)','']
  for r in c['scholarly']['references']:lead.append('- '+r['text']+' '+ ' '.join('<'+u+'>' for u in r['urls']))
  md='\n'.join(lead)+'\n';write(D/slug/filename,md)
  readers.append(entry(c,site,filename,'statement_reader',lang,'text/markdown',sha256=sha(md.encode('utf8')),bytes=len(md.encode('utf8')),source_path=name,source_sha256=source_hash,source_commit=c['ref'],scope=scope,reader_url=page))
 # One version-scoped statement ID per result, repeated across locale expressions only.
 st={'schema':'timur-automation/statement-reader/v1','work_id':work,'version_id':version,'version':c['version'],'release_tag':c['tag'],'source_commit':c['ref'],'scope':'Localized original reader statements and density bounds; no claim that every statement is a separate formal theorem. Original proof sources authoritative.','statements':statements}
 write(D/slug/'statements.json',js(st))
 return {'assets':assets,'readers':readers,'statements_url':landing+'statements.json','metadata_url':landing+'metadata.jsonld','linkset_url':landing+'linkset.json','work_id':work,'version_id':version,'statement_count':len(statements)//len(langs)}
def relations(c,site,orcid):
 m=c['discovery'];landing=site+c['slug']+'/'
 # FAIR-style links, not a claim of full FAIR profile compliance before PID registration.
 links={'item':[{'href':x['url'],'type':x['media_type'],'hreflang':x['language']} for x in m['assets']],
        'describedby':[{'href':m['metadata_url'],'type':'application/ld+json'},{'href':m['statements_url'],'type':'application/json'},{'href':landing+'citation.bib','type':'application/x-bibtex'}],
        'author':[{'href':'https://orcid.org/'+orcid}],
        'type':[{'href':'https://schema.org/ScholarlyArticle'},{'href':'https://schema.org/AboutPage'}],
        'license':[{'href':CC}],
        'alternate':[{'href':x['url'],'type':'text/markdown','hreflang':x['language']} for x in m['readers']],
        'linkset':[{'href':m['linkset_url'],'type':'application/linkset+json'}]}
 return links
def head(c,lang,site,orcid,current,relative):
 m=c['discovery'];landing=site+c['slug']+'/'
 rel=relations(c,site,orcid)
 rel['alternate']=[x for x in rel['alternate'] if x['hreflang']==lang]
 if lang!='en':
  rel={k:rel[k] for k in ('describedby','alternate','linkset')}
 def tag(k,x):
  href=x['href']
  if href.startswith(site):href=relative(current,href.removeprefix(site))
  attrs={'rel':k,'href':href,**{a:b for a,b in x.items() if a!='href'}}
  # hreflang on alternate would mix with the HTML locale alternate set; use
  # lang-specific Markdown URL plus media type and no hreflang on alternate.
  if k=='alternate':attrs.pop('hreflang',None)
  return '<link '+' '.join(a+'="'+escape(b,quote=True)+'"' for a,b in attrs.items())+'>'
 return ''.join(tag(k,x) for k,rows in rel.items() for x in rows)
def metadata(c,record,site,orcid,D,write):
 m=c['discovery'];landing=site+c['slug']+'/'
 graph={'@context':'https://schema.org',**record}
 graph['license']=CC
 graph['usageInfo']=landing+'#rights'
 graph['associatedMedia']=[{'@type':'MediaObject','@id':a['url'],'contentUrl':a['url'],'encodingFormat':a['media_type'],'inLanguage':a['language'],'name':a['role'],'license':a['license'],'usageInfo':landing+'#rights'} for a in m['assets']]
 graph['subjectOf']=[{'@type':'WebPage','url':r['reader_url'],'inLanguage':r['language'],'encoding':{'@type':'MediaObject','contentUrl':r['url'],'encodingFormat':'text/markdown'}} for r in m['readers']]
 write(D/c['slug']/'metadata.jsonld',js(graph))
 links=relations(c,site,orcid)
 # RFC 9264 section 4.2.4.1: repeatable hreflang is an array in JSON.
 encoded={k:[{a:([b] if a=='hreflang' else b) for a,b in target.items()} for target in rows] for k,rows in links.items()}
 linkset=[{'anchor':landing,**encoded}]
 for a in m['assets']:
  linkset.append({'anchor':a['url'],'collection':[{'href':landing,'type':'text/html'}]})
 for r in m['readers']:linkset.append({'anchor':r['url'],'collection':[{'href':landing,'type':'text/html'}]})
 for u in (m['metadata_url'],m['statements_url'],landing+'citation.bib'):linkset.append({'anchor':u,'describes':[{'href':landing,'type':'text/html'}]})
 write(D/c['slug']/'linkset.json',js({'linkset':linkset}))
def llms(D,records,site,write):
 lines=['# Timur Automation','','> Mathematical research publications, source manuscripts, exact statement readers and verification evidence. Localized readers are not separate publications.','','## Research papers']
 full=['# Timur Automation — English research statement readers','','> Source-backed abstracts and statements, not complete proof manuscripts. The exact full TeX and PDF links are included.']
 for r in records:
  d=r['discovery'];w=r['work'];reader=d['readers'][0]
  assert reader['language']=='en'
  lines+=['- ['+w['name']+']('+reader['url']+'): '+r['version']+'; research overview and statement reader. Full proof materials are linked within.','  - [Canonical article]('+w['url']+')'+((' · [Version DOI]('+r['doi']['url']+')') if r.get('doi') else ''),'  - [Metadata]('+d['metadata_url']+')','  - [Statements]('+d['statements_url']+')','  - [Linkset]('+d['linkset_url']+')']
  full+=['','---','',(D/reader['url'].removeprefix(site)).read_text(encoding='utf8').rstrip()]
 lines+=['','## Machine-readable resources','- [Research index]('+site+'research-index.json): current works, current asset hashes and exact version provenance.','- [Combined English statement readers]('+site+'llms-full.txt): abstracts, statements, references and full proof links.','- [Atom feed]('+site+'atom.xml): research updates.','- [Sitemap]('+site+'sitemap.xml): localized reader URLs.','','Registered version DOIs in the index identify the corresponding public research publications; works without a confirmed registration are cited by their exact GitHub release.']
 write(D/'llms.txt','\n'.join(lines)+'\n');write(D/'llms-full.txt','\n'.join(full)+'\n')
