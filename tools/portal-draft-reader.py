import ast,hashlib,html,importlib,json,posixpath,re,shutil,subprocess,sys,urllib.parse,os
from pathlib import Path,PurePosixPath
from datetime import date as ISODate
from markdown_it import MarkdownIt
from pypdf import PdfReader
def rd(p):return json.loads(Path(p).read_text(encoding='utf-8-sig'))
def sha(b):return hashlib.sha256(b).hexdigest()
owner=Path(sys.argv[1]); worktree=Path(sys.argv[2]); source=Path(sys.argv[3]); D=Path(sys.argv[4]); proof=Path(sys.argv[5]); katex=Path(sys.argv[6]); slug=sys.argv[7]
record=rd(worktree/'publications'/f'{slug}.json'); c=dict(record['config']); assert not c['tag'] and record['registration'] is None
root=D/slug;root.mkdir(parents=True,exist_ok=True); G=owner
sys.path.insert(0,str(owner/'tools'))
scholarly=importlib.import_module('portal-scholarly');discovery=importlib.import_module('portal-discovery');integrity=importlib.import_module('portal-integrity');live=importlib.import_module('portal-live');catalogue_ui=importlib.import_module('portal-catalogue')
current=record['catalogue']['current_publication']; assets=current['assets']
for a in assets:
    n=a['name'];dst=root/n
    if n=='Proof-materials.zip':
        assert sha(proof.read_bytes())==a['sha256']
        if not dst.exists():os.link(proof,dst)
    else:
        b=subprocess.check_output(['git','-C',str(source),'show',c['ref']+':'+n]);assert sha(b)==a['sha256'],n;dst.write_bytes(b)
    assert dst.stat().st_size==a['size'] and sha(dst.read_bytes())==a['sha256'],n
for prev in record['catalogue']['previous_publications']:
    for a in prev['assets']:
        if a['name'].endswith('.pdf'):
            dst=root/'history'/prev['release_tag']/a['name'];dst.parent.mkdir(parents=True,exist_ok=True)
            b=subprocess.check_output(['git','-C',str(source),'show',prev['source_commit']+':'+a['name']]);assert sha(b)==a['sha256'];dst.write_bytes(b)
for n in ('style.css','portal.css','reading-design.css','theme-init.js','portal.js'):
    shutil.copy2(owner/'docs'/n,D/n)
renderer=(owner/'tools/build-portal.py').read_text(encoding='utf-8');tree=ast.parse(renderer)
names={'work_langs','route','relative','E','link','puburl','date','compact_results','scientific_status','language_note','author_display','locale_nav','portal_asset_url','header','footer','section','listlinks','pdf_link','protect','resolve','render','topic_list','topic_page','file_items','m7_table','paper','topic_background','blobsha'}
const={'MONTHS','READING','MODE_LABELS','PAGE_UNIT','FULL_VIEW'}
body=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names or isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id in const for t in n.targets)]
assert {n.name for n in body if isinstance(n,ast.FunctionDef)}==names
exec(compile(ast.Module(body=body,type_ignores=[]),str(owner/'tools/build-portal.py'),'exec'),globals())
L=rd(owner/'tools/portal-locales.json');langs=list(L);READ_UI=rd(owner/'tools/portal-reading-labels.json');EXTRA=rd(owner/'tools/portal-context.json')
ORCID='0009-0009-0068-8582';author='Timur Bakhodirkhodzhaev';author_ru=author;brand='Timur Automation';site='http://127.0.0.1:8780/';indexing='preview_noindex'
native={'en':'English','ru':'Русский','es':'Español','ja':'日本語','zh-Hans':'简体中文','zh-Hant':'繁體中文'}
math=[];pending={};generated={};reader_stats=[];link_notes=[];LIVE=[];PROGRESS={};RESEARCH_STATUS={slug:record['status']}
md=MarkdownIt('commonmark',{'html':False,'linkify':False}).enable('table')
H={slug:record['history']};TOPIC_SPEC={slug:record['topics']};tex=(root/c['manuscript_source']).read_text(encoding='utf-8');rt=(root/c['reader']).read_text(encoding='utf-8')
title=rt.splitlines()[0].removeprefix('# ').strip();titles={slug:{'en':title}}
sectiontext=rt.split('## Main results',1)[1].split('## Scope',1)[0].strip()
reader={(slug,'en'):(c['reader'],'',sectiontext)}
parts=re.split(r'^### (\d+)\. (.+)$',sectiontext,flags=re.M);records=[]
for i in range(1,len(parts),3):
    num=int(parts[i]);bodytext=parts[i+2].strip();records.append({'number':num,'title':parts[i+1].strip(),'source_markdown':bodytext,'kind':'statement','language':'en','source_path':c['reader'],'id':site+slug+'/#preview-result-'+str(num)})
assert len(records)==c['statement_count']
for t in record['topics']:
    assert [sha(records[n-1]['source_markdown'].encode()) for n in t['results']]==t['statement_hashes'],t['slug']
scholarly.SOURCE[c['w']]={'en':c['manuscript_source']};scholarly.MSC[c['w']]=c['msc']
meta=rd(root/'article-metadata.json')
keywords=meta.get('keywords',[])
if isinstance(keywords,dict):keywords=keywords.get('en',[])
c.update(slug=slug,url='https://github.com/TimurAutomation/'+c['repo'],tag='',release='https://github.com/TimurAutomation/'+c['repo']+'/releases',registration=None,assets=assets,page_counts={n:len(PdfReader(root/n).pages) for n in c['pdfs'].values()},scholarly={'abstracts':{'en':scholarly.abstract_md(tex,c['w'],'en')},'sources':{'en':{'path':c['manuscript_source'],'commit':c['ref']}},'keywords':{'en':keywords},'msc':c['msc'],'references':scholarly.refs(tex.replace(r'\le\ell','≤ℓ'),c['reference_count'])},bib=re.sub(r'^\s*doi\s*=\s*\{[^}]+\},?\s*\n','',(root/'citation.bib').read_text(encoding='utf-8'),flags=re.M|re.I),discovery={'assets':[{'url':site+slug+'/'+c['manuscript_source'],'role':'article_source','language':'en'}]})
for ref in c['scholarly']['references']:
    originals=re.split(r'\\bibitem\{([^}]+)\}\s*',tex.split(r'\begin{thebibliography}',1)[1].split(r'\end{thebibliography}',1)[0])[1:]
    ref['source_tex']=dict(zip(originals[::2],originals[1::2]))[ref['key']].strip()
C={slug:c};trees={(c['w'],c['ref']):{a['name']:blobsha((root/a['name']).read_bytes()) for a in assets if a['name']!='Proof-materials.zip'}}
def evidence(c,ref,n):
    assert ref==c['ref'] and n in trees[(c['w'],ref)],n
    return slug+'/'+n
discovery.head=lambda *a,**k:''
(root/'statements.json').write_text(json.dumps({'scope':'local preview','statements':records},ensure_ascii=False,indent=2),encoding='utf-8')
shutil.copy2(root/c['reader'],root/'article.md')
(root/'metadata.jsonld').write_text(json.dumps({'scope':'local preview only','title':title,'source_commit':c['ref'],'registered_doi':None,'public_release':None}),encoding='utf-8')
(root/'linkset.json').write_text(json.dumps({'scope':'local preview only','repository':c['url']}),encoding='utf-8')
TOPIC_PAGES=[{**t,'work':slug,'path':slug+'/'+t['slug']+'/index.html','url':site+slug+'/'+t['slug']+'/','labels':{'en':t['title']},'work_id':site+slug+'/#preview','statement_ids':[records[n-1]['id'] for n in t['results']]} for t in record['topics']]
pages={slug+'/index.html':paper('en',slug,c)}
for row in TOPIC_PAGES:pages[row['path']]=topic_page(row)
js='const k=require(process.argv[1]);let s="";process.stdin.setEncoding("utf8");process.stdin.on("data",x=>s+=x);process.stdin.on("end",()=>{const out=JSON.parse(s).map(x=>{try{return {key:x.key,html:k.renderToString(x.tex,{displayMode:x.display,throwOnError:true,trust:false,strict:"ignore",output:"htmlAndMathml",maxExpand:1000})}}catch(e){return {key:x.key,error:String(e),tex:x.tex}}});console.log(JSON.stringify(out));});'
r=subprocess.run(['node','-e',js,str(katex)],input=json.dumps(math,ensure_ascii=False).encode(),capture_output=True,check=True)
results=json.loads(r.stdout);errors=[x for x in results if 'error' in x];assert not errors,errors[:5]
for path,s in pages.items():
    for x in results:s=s.replace(x['key'],x['html'])
    for a in assets:s=s.replace(c['url']+'/releases/download//'+a['name'],relative(path,slug+'/'+a['name']))
    s=re.sub(r'<script type="application/ld\+json">.*?</script>','',s,flags=re.S);s=re.sub(r'<meta name="citation_[^"]+"[^>]*>','',s)
    s=s.replace('<main id="content" class="shell">','<main id="content" class="shell"><p class="source-note" role="note">Local review of unpublished revision '+html.escape(c['version'])+'. Reserved DOI is not registered. Earlier public release remains available in Version history.</p>',1)
    assert 'PORTALMATH' not in s and 'noindex,nofollow' in s and '/releases/download//' not in s
    f=D/path;f.parent.mkdir(parents=True,exist_ok=True);f.write_text(s,encoding='utf-8')
assert (root/'index.html').read_text(encoding='utf-8').count('class="result-entry"')==len(records)
assert not link_notes,link_notes
(D/'preview-receipt.json').write_text(json.dumps({'scope':'local only','renderer_sha256':sha(renderer.encode()),'source_commit':c['ref'],'pages':len(pages),'topics':len(TOPIC_PAGES),'math':len(math)},indent=2),encoding='utf-8')
print('NATIVE_READER_OK',len(pages),len(math))
