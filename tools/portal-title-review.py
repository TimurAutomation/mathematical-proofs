'''Local-only controlled LaTeX title review. No source or published file is modified.'''
from pathlib import Path
import hashlib,io,json,os,re,subprocess,threading,urllib.parse
from pypdf import PdfReader,PdfWriter
LOCK=threading.Lock()
PRESETS={
 'current':{'size':21,'leading':25,'width':113,'gap':12,'author':14,'inline':0},
 'A':{'size':20,'leading':24,'width':100,'gap':12,'author':12,'inline':0},
 'B':{'size':19,'leading':23,'width':106,'gap':14,'author':12,'inline':1},
 'C':{'size':18,'leading':22,'width':100,'gap':14,'author':11,'inline':1},
}
LIMITS={'size':(17,22),'leading':(20,28),'width':(95,113),'gap':(6,22),'author':(10,15),'inline':(0,1)}
def sha(b):return hashlib.sha256(b).hexdigest()
def settings(query):
    if set(query)-set(LIMITS):raise ValueError('unknown control')
    q={}
    for k,(lo,hi) in LIMITS.items():
        v=query.get(k,[str(PRESETS['B'][k])])
        if len(v)!=1 or not re.fullmatch(r'\d{1,3}',v[0]):raise ValueError('invalid number')
        n=int(v[0])
        if not lo<=n<=hi:raise ValueError('out of range')
        q[k]=n
    if q['leading']<q['size']+2:raise ValueError('leading must be at least title size + 2')
    return q
def compile_variant(root,q):
    root=Path(root).resolve()
    cfg=json.loads((root/'config.json').read_bytes());raw=(root/'baseline.tex').read_bytes()
    if sha(raw)!=cfg['source_sha256']:raise ValueError('baseline changed')
    key=sha(json.dumps(q,sort_keys=True).encode()+raw)[:20];work=root/'variants'/key
    with LOCK:
        if (work/'first.pdf').exists() and (work/'result.json').exists():
            a=json.loads((work/'result.json').read_bytes())
            if sha((work/'first.pdf').read_bytes())==a['first_sha256']:return work,a
        variants=root/'variants';variants.mkdir(exist_ok=True)
        if not work.exists() and len(list(variants.iterdir()))>=64:raise ValueError('64 review variants already retained; select an existing one')
        work.mkdir(exist_ok=True)
        s=raw.decode('utf8').replace('\r\n','\n')
        old=r'\fontsize{21}{25}\selectfont\bfseries\@title\par'
        assert s.count(old)==1
        s=s.replace(old,fr'\fontsize{{{q["size"]}}}{{{q["leading"]}}}\selectfont\bfseries\@title\par')
        assert s.count(r'1.13\textwidth')==1
        s=s.replace(r'1.13\textwidth',f'{q["width"]/100:.2f}'+r'\textwidth')
        assert s.count(r'\vspace{12pt}')==1;s=s.replace(r'\vspace{12pt}',fr'\vspace{{{q["gap"]}pt}}')
        assert s.count(r'{\large\@author\par}')==1;s=s.replace(r'{\large\@author\par}',r'{\large\@author\par}' if q['author']==14 else fr'{{\fontsize{{{q["author"]}}}{{{q["author"]+3}}}\selectfont\@author\par}}')
        if q['inline']:
            doi=r'\href{https://doi.org/10.5281/zenodo.25118664}{\underline{DOI}}'
            old=r'\\[5pt]'+doi
            assert s.count(old)==1;s=s.replace(old,'')
            old=r'\vspace{4pt}{\small\@date\par}'
            assert s.count(old)==1;s=s.replace(old,r'\vspace{5pt}{\small '+doi+r'\quad\@date\par}')
        # Exact body preservation: all scientific content starts after maketitle.
        assert s.split(r'\begin{document}',1)[1]==raw.decode('utf8').replace('\r\n','\n').split(r'\begin{document}',1)[1]
        (work/'Article.en.tex').write_text(s,encoding='utf8',newline='\n')
        env=dict(os.environ,TECTONIC_CACHE_DIR=cfg['cache'],FONTCONFIG_FILE=cfg['fonts'])
        c=subprocess.run([cfg['tectonic'],'-C','--untrusted','Article.en.tex'],cwd=work,env=env,capture_output=True,timeout=120)
        if c.returncode:raise ValueError('LaTeX compilation failed: '+c.stderr.decode(errors='replace')[-600:])
        pdf=work/'Article.en.pdf';r=PdfReader(pdf);w=PdfWriter();w.add_page(r.pages[0]);w.write(work/'first.pdf')
        first=r.pages[0].extract_text() or ''
        if not all(x in first for x in ('Optimal densities','Timur Bakhodirkhodzhaev','Abstract','Keywords:','MSC2020:')):raise ValueError('front matter missing or moved')
        links=[x.get_object().get('/A',{}).get('/URI') for x in r.pages[0].get('/Annots',[])]
        if links.count('https://doi.org/10.5281/zenodo.25118664')!=1:raise ValueError('DOI link mismatch')
        a={'settings':q,'source_sha256':sha(s.encode()),'baseline_sha256':cfg['source_sha256'],'first_sha256':sha((work/'first.pdf').read_bytes()),'full_sha256':sha(pdf.read_bytes()),'pages':len(r.pages),'status':'PREVIEW_ONLY'}
        (work/'result.json').write_text(json.dumps(a,indent=2),encoding='utf8')
        return work,a
def response(root,name,query):
    root=Path(root)
    if name in ('__layout','__layout/','__layout/index.html'):return (root/'index.html').read_bytes(),'text/html; charset=utf-8'
    if name=='__layout/presets.json':return json.dumps(PRESETS).encode(),'application/json'
    if name not in ('__layout/first.pdf','__layout/full.pdf','__layout/settings.json'):raise ValueError('unknown title review route')
    q=settings(urllib.parse.parse_qs(query,strict_parsing=True));work,a=compile_variant(root,q)
    if name.endswith('.json'):return json.dumps(a,indent=2).encode(),'application/json'
    return (work/('first.pdf' if name.endswith('first.pdf') else 'Article.en.pdf')).read_bytes(),'application/pdf'
