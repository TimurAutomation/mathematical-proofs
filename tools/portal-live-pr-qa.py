"""PR gate for the existing research stream. No publishing or DOI operation."""
import argparse, hashlib, importlib, json, subprocess, urllib.parse, urllib.request
from pathlib import Path
m=importlib.import_module('portal-live')
G=Path(__file__).resolve().parents[1]
def compare(old,new):
    a=old.get('research',[]); b=new.get('research',[])
    m.validate(a); m.validate(b)
    old_ids={e['id'] for e in a};old_rows={k:[e for e in a if e['id']==k] for k in old_ids}
    new_rows={k:[e for e in b if e['id']==k] for k in old_ids}
    if any(new_rows[k][:len(rows)]!=rows for k,rows in old_rows.items()):raise ValueError('published research history was rewritten')
    if new.get('notes')!=old.get('notes'):raise ValueError('legacy notes changed in research-only PR')
    known={(e['id'],e['revision']) for e in a}
    return [e for e in b if (e['id'],e['revision']) not in known]
def check_evidence(entries):
    checked={}
    for e in entries:
        for s in e['evidence']:
            if s['url'] in checked:
                if checked[s['url']]!=s['sha256']:raise ValueError('conflicting public evidence pins')
                continue
            u=urllib.parse.urlsplit(s['url'])
            owner,repo,_,ref,*path=u.path.strip('/').split('/')
            if any(urllib.parse.unquote(x) in ('.','..') for x in path):raise ValueError('unsafe public evidence path')
            target='https://raw.githubusercontent.com/'+ '/'.join([owner,repo,ref,*path])
            with urllib.request.urlopen(target,timeout=20) as r:
                if urllib.parse.urlsplit(r.geturl()).hostname!='raw.githubusercontent.com':raise ValueError('unexpected evidence redirect')
                if hashlib.sha256(r.read()).hexdigest()!=s['sha256']:raise ValueError('public evidence hash mismatch: '+s['label'])
                checked[s['url']]=s['sha256']
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--base',required=True);p.add_argument('--verify-public-bytes',action='store_true'); a=p.parse_args()
    s=importlib.import_module('portal-source')
    def stream(src):
        if 'portal-source/catalogue.json' in src.files('portal-source'):
            meta,*_,events=s.load(src);return {**meta['notes'],'research':events}
        return src.get('tools/portal-notes.json')
    old=stream(s.Revision(G,a.base));new=stream(s.Disk(G));rows=compare(old,new)
    if a.verify_public_bytes:check_evidence(rows)
    print(f'PASS append-only history; {len(rows)} new research revisions; public bytes '+('checked' if a.verify_public_bytes else 'not checked'))
