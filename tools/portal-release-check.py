"""Verify complete deterministic deploy output and bind it to a Git commit."""
import argparse, hashlib, importlib, json, os, re, subprocess
from pathlib import Path
G=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def fingerprint():
    return {p.relative_to(G/'docs').as_posix():sha(p) for p in sorted((G/'docs').rglob('*')) if p.is_file() and p.name!='deployment.json'}
def verify(expected):
    current=fingerprint()
    if current!=json.loads(expected.read_bytes()):raise ValueError('offline rebuild differs from hydrated build')
    src=importlib.import_module('portal-source');live=importlib.import_module('portal-live')
    _,works,_,records,events=src.load(src.Disk(G));live.validate(events)
    m=json.loads((G/'portal-build-manifest.json').read_bytes());assert m['discovery']['indexing']=='release_primary_indexable' and not m['formula_render_errors']
    for path in m['generated_pages']:assert (G/'docs'/path).is_file()
    forbidden=re.compile(r'(?i)OptimaV2|docs[/\\]handoffs|portal-stable-evidence|original_path|queue_tags')
    for p in (G/'docs').rglob('*.html'):
        assert p.name not in ('proof-source.html','note-source.html'),p
        if '/research/' in p.as_posix():assert not forbidden.search(p.read_text(encoding='utf8')),p
    print('PASS deterministic site:',len(current),'files;',len(works),'works;',len(events),'research revisions;',len(m['generated_pages']),'HTML pages')
def main():
    a=argparse.ArgumentParser();sub=a.add_subparsers(dest='cmd',required=True)
    sub.add_parser('fingerprint');p=sub.add_parser('verify');p.add_argument('--expected',type=Path,required=True)
    p=sub.add_parser('stamp');p.add_argument('--commit',required=True)
    x=a.parse_args()
    if x.cmd=='fingerprint':print(json.dumps(fingerprint(),sort_keys=True));return
    if x.cmd=='verify':verify(x.expected);return
    assert re.fullmatch(r'[0-9a-f]{40}',x.commit) and subprocess.check_output(['git','rev-parse','HEAD'],cwd=G,text=True).strip()==x.commit
    manifest=G/'portal-build-manifest.json'
    (G/'docs/deployment.json').write_text(json.dumps({'commit':x.commit,'manifest_sha256':sha(manifest),'workflow_run':os.environ.get('GITHUB_RUN_ID')},indent=2)+'\n',encoding='utf8')
if __name__=='__main__':main()
