"""Prepare the pinned public renderer; no machine-local research sources."""
from pathlib import Path
import argparse, base64, hashlib, io, tarfile, urllib.request
URL='https://registry.npmjs.org/katex/-/katex-0.16.22.tgz'
INTEGRITY='XCHRdUw4lf3SKBaJe4EvgqIuWwkPSo9XoeO8GjQW94Bp7TWv9hNhzZjZ+OH9yf1UmLygb7DIT5GSFQiyt16zYg=='
def prepare(root):
    root=Path(root);root.mkdir(parents=True,exist_ok=True)
    p=root/'katex-0.16.22.tgz'
    if not p.exists():
        with urllib.request.urlopen(URL,timeout=60) as r:b=r.read()
        if base64.b64encode(hashlib.sha512(b).digest()).decode()!=INTEGRITY:raise ValueError('KaTeX package integrity mismatch')
        p.write_bytes(b)
    b=p.read_bytes()
    if base64.b64encode(hashlib.sha512(b).digest()).decode()!=INTEGRITY:raise ValueError('KaTeX package integrity mismatch')
    with tarfile.open(fileobj=io.BytesIO(b),mode='r:gz') as t:
        t.extractall(root,filter='data')
    print('PASS pinned KaTeX 0.16.22')
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('--inputs',type=Path,required=True);prepare(a.parse_args().inputs)
