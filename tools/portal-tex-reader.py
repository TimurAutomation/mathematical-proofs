"""Project exact TeX statement environments and reviewed result spans."""
import hashlib
import re
from io import BytesIO
from pypdf import PdfReader

def project(tex,pdf,config,resolve_pdf=None):
 spec=config['tex_reader']
 if 'reviewed_projection' in spec:
  return reviewed_projection(tex,pdf,config,spec,resolve_pdf)
 pages=[' '.join((x.extract_text() or '').split()) for x in PdfReader(BytesIO(pdf)).pages]
 title=re.search(r'\\title\{([^{}]+)\}',tex);assert title,'missing manuscript title'
 env=re.compile(r'\\begin\{(theorem|lemma)\}(?:\[([^\]]+)\])?(?:\\label\{[^}]+\})?\s*(.*?)\\end\{\1\}',re.S)
 matches=list(env.finditer(tex));assert len(matches)==spec['environment_count']
 def convert(t):
  t=t.replace(r'\[','\n\n$$\n').replace(r'\]','\n$$\n\n')
  t=t.replace(r'\begin{align*}','\n\n$$\n'+r'\begin{aligned}').replace(r'\end{align*}',r'\end{aligned}'+'\n$$\n\n')
  for old,new in spec.get('literal_replacements',[]):
   t=t.replace(old,new)
  for macro,value in spec.get('math_macros',{}).items():
   t=re.sub(r'\\'+re.escape(macro)+r'(?![A-Za-z])',lambda _:value,t)
  return t.strip()
 rows=[]
 for i,m in enumerate(matches,1):
  kind=m[1].capitalize();name=m[2] or spec['untitled'][str(i)]
  pat=re.compile(r'\b'+kind+r'\s*'+str(i)+r'\s*[\.(]')
  hits=[j+1 for j,t in enumerate(pages) if pat.search(t)];assert hits,(kind,i)
  pg=hits[0];body=convert(m[3])
  for extra in spec.get('proof_spans',[]):
   if extra['statement_title']!=name:continue
   proof=tex[m.end():tex.index(r'\end{proof}',m.end())]
   start=proof.index(extra['start']);end=proof.index(extra['end'],start)
   formula=proof[start:end].strip()
   body+='\n\n'+extra['intro']+'\n\n$$\n'+formula+'\n$$\n\n'+extra['outro']
  rows.append((f'{kind} {i} — {name}',f'[Statement and proof in the article]({spec["pdf"]}#page={pg}).\n\n'+body))
 for extra in spec.get('result_spans',[]):
  lo=tex.index(extra['start']);hi=tex.index(extra['end'],lo)
  body=convert(tex[lo:hi].strip())
  for old,new in extra.get('replacements',[]):body=body.replace(old,new)
  pg=extra['page'];ap=extra['appendix_page'];appendix_pdf=extra.get('appendix_pdf',spec['pdf'])
  assert appendix_pdf in config['pdfs'].values(),('unknown appendix PDF',appendix_pdf)
  if appendix_pdf==spec['pdf']:appendix_pages=len(pages)
  else:
   assert resolve_pdf is not None,('appendix PDF bytes required',appendix_pdf)
   appendix_pages=len(PdfReader(BytesIO(resolve_pdf(appendix_pdf))).pages)
  assert 1<=pg<=len(pages) and 1<=ap<=appendix_pages
  rows.append((extra['title'],f'[Statement and proof in the article]({spec["pdf"]}#page={pg}) · [Evaluated residue tables]({appendix_pdf}#page={ap}).\n\n'+body))
 assert len(rows)==config['statement_count']
 return '# '+title[1]+'\n\n## Abstract\n\nThe published manuscript gives the original abstract.\n\n## Main results\n\n'+'\n\n'.join(f'### {i}. {t}\n\n{body}' for i,(t,body) in enumerate(rows,1))+'\n\n## Source note\n\nStatement projection of the exact published LaTeX manuscript. See the article for complete definitions and proofs.\n'

def reviewed_projection(tex,pdf,config,spec,resolve_pdf):
 # A portal-owned derivative, never a purported file in the article release.
 # Pin all authoritative inputs and the independently reviewed presentation.
 pin=spec['reviewed_projection'];slug=config['repo']
 assert re.fullmatch(r'[a-z0-9][a-z0-9-]*',slug)
 assert config['english_only'] and config['reader']==config['manuscript_source']
 assert config['ref']==pin['source_commit']
 h=lambda x:hashlib.sha256(x).hexdigest()
 assert h(tex.replace('\r\n','\n').encode())==pin['source_text_sha256']
 assert h(pdf)==pin['article_pdf_sha256']
 companion=pin['supplement_pdf']
 assert companion in config['pdfs'].values() and resolve_pdf is not None
 supplement=resolve_pdf(companion)
 assert h(supplement)==pin['supplement_pdf_sha256']
 b=pin['markdown'].encode('utf8')
 assert h(b)==pin['projection_sha256']
 projected=b.decode('utf8').replace('\r\n','\n')
 title=re.search(r'\\title\{([^{}]+)\}',tex)
 assert title and projected.startswith('# '+title[1]+'\n')
 numbered=[int(x) for x in re.findall(r'^### (\d+)\. ',projected,re.M)]
 assert numbered==list(range(1,config['statement_count']+1))
 for name,current in ((spec['pdf'],pdf),(companion,supplement)):
  limit=len(PdfReader(BytesIO(current)).pages)
  refs=re.findall(re.escape(name)+r'#page=(\d+)',projected)
  assert refs and all(1<=int(x)<=limit for x in refs)
 return projected
