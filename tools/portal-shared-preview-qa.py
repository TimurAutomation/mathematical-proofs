"""Exercise the actual shared server and registry using two real native articles.

The omitted-record baseline exists only in this temporary regression fixture.
No new publication identity, proof, release, or DOI is manufactured.
"""
import copy, importlib, json, subprocess, sys, tempfile, threading, urllib.request, urllib.error
from pathlib import Path
p=importlib.import_module('portal-shared-preview')
def run(root):
    root=Path(root);source=p.source
    _,works,ordered,_,_=source.load(source.Disk(root))
    chosen=[s for s in ordered[3:] if works[s].get('topics')][:2]
    assert len(chosen)==2,'two actual topic-bearing English works required'
    with tempfile.TemporaryDirectory(prefix='portal-shared-preview-qa-') as tmp:
        tmp=Path(tmp);r=tmp/'registry';r.mkdir()
        full=p.make_base(r,root,p.git(root,'rev-parse','HEAD'))
        initial=copy.deepcopy(full)
        for slug in chosen:
            del initial['records'][slug]
            del initial['record_files']['publications/'+slug+'.json']
            initial['files']={k:v for k,v in initial['files'].items() if not p.own_route(k,slug)}
        # Remove the two actual published cards/groups only from a throwaway
        # baseline; the submitted entries below restore exact native fragments.
        for cur in full['homes']:
            body=p.bytes_pin(r,full['files'][cur]).decode('utf8');blocks=p.Blocks(body)
            cards=dict(blocks.cards);groups=dict(blocks.groups)
            for s in chosen:
                body=p.replace_once(body,cards.pop(s),'')
                body=p.replace_once(body,groups.pop(s),'')
            body=p.counts(body,len(blocks.cards),p.count_topics(blocks.groups),len(cards),p.count_topics(groups))
            f=tmp/'fixture-home.html';f.write_bytes(body.encode('utf8'))
            initial['files'][cur]=p.pin(r,f,tmp)
        initial=p.seal(initial)
        p.set_base(r,initial)
        baseline=p.state(r)
        entries=[p.native_entry(r,initial,s,works[s],root,check_other=False) for s in chosen]
        inputs=[]
        for i,e in enumerate(entries):
            f=tmp/f'entry-{i}.json';f.write_text(json.dumps(e),encoding='utf8');inputs.append(f)
        code=("import sys,json,importlib;sys.path.insert(0,sys.argv[1]);"
              "p=importlib.import_module('portal-shared-preview');"
              "p.register_entry(sys.argv[2],json.load(open(sys.argv[3],encoding='utf8')),sys.argv[4])")
        def child(i):
            return subprocess.Popen([sys.executable,'-B','-c',code,str(root/'tools'),str(r),str(inputs[i]),initial['token']],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        # Separate processes enter the same registry independently.
        procs=[child(0),child(1)]
        for proc in procs:
            out,err=proc.communicate(timeout=90)
            assert proc.returncode==0,(out,err)
        both=p.state(r);homes,active,status=p.combined(r,both)
        assert set(active)==set(chosen) and status['publications']==len(works)
        assert p.effective_source(r,both,active)[1]==works
        assert status['topics']==p.count_topics(p.Blocks(p.bytes_pin(r,full['files']['index.html']).decode()).groups)
        for cur,html in homes.items():
            got=p.Blocks(html);expected=p.Blocks(p.bytes_pin(r,full['files'][cur]).decode())
            assert got.cards==expected.cards and got.groups==expected.groups
        # A retry cannot create a duplicate or change the generation.
        assert p.register_entry(r,entries[0],initial['token'])==both
        collision=p.seal({**entries[0],'kind':'conflict-control'})
        try:p.register_entry(r,collision,initial['token'])
        except ValueError:pass
        else:raise AssertionError('stale same-slug writer accepted')
        invalid=copy.deepcopy(entries[0]);invalid['fragments']['index.html']['card']='';invalid=p.seal(invalid)
        try:p.register_entry(r,invalid,initial['token'],entries[0]['token'])
        except ValueError:pass
        else:raise AssertionError('broken combined catalogue accepted')
        assert p.state(r)==both,'rejected update changed last good state'
        # Reset only the private fixture, then apply in reverse order.
        with p.locked(r):p.atomic_json(r/'state.json',baseline)
        p.register_entry(r,entries[1],initial['token'])
        reverse=p.register_entry(r,entries[0],initial['token'])
        assert p.combined(r,reverse)[0]==homes,'arrival order changed combined output'
        server=p.make_server(r,0);thread=threading.Thread(target=server.serve_forever,daemon=True);thread.start()
        url='http://127.0.0.1:'+str(server.server_port)+'/'
        opener=urllib.request.build_opener(urllib.request.ProxyHandler({}))
        try:
            def get(path,method='GET'):
                with opener.open(urllib.request.Request(url+path,method=method),timeout=10) as res:
                    assert res.status==200 and res.headers['X-Robots-Tag']=='noindex, nofollow'
                    return res.read(),res.headers
            home,_=get('?catalogue=topics');assert b'/__preview/status.json' in home
            got=p.Blocks(home.decode());assert set(got.cards)==set(works)
            live=json.loads(get('__preview/status.json')[0]);assert set(live['entries'])==set(chosen)
            local_index=get('__preview/README.md')[0].decode()
            assert all(s in local_index for s in works)
            for s in chosen:
                assert json.loads(get('__preview/publications/'+s+'.json')[0])==works[s]
                assert b'class="article-nav"' in get(s+'/')[0]
                t=works[s]['topics'][0]['slug'];assert b'class="topic-article"' in get(s+'/'+t+'/')[0]
                pdf=s+'/Article.en.pdf';_,headers=get(pdf,'HEAD')
                assert int(headers['Content-Length'])==entries[chosen.index(s)]['files'][pdf]['size']
            try:get('%2e%2e/state.json')
            except urllib.error.HTTPError as e:assert e.code==404
            else:raise AssertionError('registry became web accessible')
            # Main later accepts both exact records: overlay is promoted,
            # never duplicated, and the same server sees the new epoch.
            p.set_base(r,full,initial['token'])
            accepted=json.loads(get('__preview/status.json')[0])
            assert accepted['publications']==len(works) and all(v['state']=='accepted' for v in accepted['entries'].values())
            assert accepted['epoch']>live['epoch']
            assert p.Blocks(get('')[0].decode()).cards==p.Blocks(p.bytes_pin(r,full['files']['index.html']).decode()).cards
        finally:server.shutdown();server.server_close();thread.join(timeout=10)
        print('PASS shared localhost: two real concurrent article additions',chosen,'in both orders; exact all-locale cards/topics; retry, conflict, failed-generation rollback, HTTP/PDF, promotion',flush=True)
if __name__=='__main__':run(Path(__file__).resolve().parents[1])
