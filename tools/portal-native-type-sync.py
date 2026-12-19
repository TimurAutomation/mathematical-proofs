"""Strict read-only Zenodo and DataCite check for the scoped one-time type sync."""
from concurrent.futures import ThreadPoolExecutor
from urllib.error import URLError
from urllib.request import Request,urlopen
from urllib.parse import urlsplit
import json,re,time


def require(ok,message):
    if not ok:raise ValueError(message)


def read_public(url):
    endpoint=urlsplit(url)
    for attempt in range(3):
        try:
            request=Request(url,headers={'Accept':'application/json','User-Agent':'OpenMathLab-Portal-CI/1.0'})
            with urlopen(request,timeout=12) as res:
                reached=urlsplit(res.url)
                require((reached.scheme,reached.hostname,reached.path)==(endpoint.scheme,endpoint.hostname,endpoint.path),'unexpected public API redirect')
                return json.load(res)
        except (URLError,TimeoutError) as error:
            if attempt==2:raise ValueError(f'public registry unavailable: {endpoint.hostname}{endpoint.path}: {error}') from error
            time.sleep(1+attempt)


def validate(d,zenodo,datacite):
    doi=d['doi'];concept=d['concept_doi'];rid=doi.rsplit('.',1)[-1]
    require(d['resource_type']=='publication' and d['state']=='findable','expected Publication registration: '+doi)
    meta=zenodo['metadata'];rt=meta['resource_type']
    require(str(zenodo['id'])==rid and zenodo['doi']==doi and zenodo['conceptdoi']==concept and zenodo.get('status')=='published','wrong/unpublished native Zenodo version: '+doi)
    require(meta['title']==d['title'] and meta['version']==d['version'],'Zenodo title or version drift: '+doi)
    require(rt.get('type')=='publication' and not rt.get('subtype') and rt.get('id','publication')=='publication','Zenodo is not native Publication: '+doi)
    actual=zenodo['files'];expected=d['assets']
    a={row['key']:(row['size'],row['checksum']) for row in actual}
    b={row['name']:(row['size'],row['zenodo_checksum']) for row in expected}
    require(bool(a) and len(a)==len(actual) and len(b)==len(expected) and a==b,'native Zenodo PDF/artifact identity changed: '+doi)
    data=datacite['data'];v=data['attributes']
    require(data['id']==v['doi']==doi and v['state']=='findable' and v['version']==d['version'],'wrong/not-findable DataCite version: '+doi)
    require(any(x.get('title')==d['title'] for x in v['titles']),'DataCite title drift: '+doi)
    require(any(x.get('relationType')=='IsVersionOf' and x.get('relatedIdentifier')==concept for x in v['relatedIdentifiers']),'DataCite concept DOI drift: '+doi)
    require(v['types']['resourceTypeGeneral']=='Text','DataCite has not recorded Zenodo Publication as Text: '+doi)
    require(urlsplit(v['url']).hostname=='zenodo.org' and (v['url'].endswith('/'+rid) or v['url'].endswith('/'+doi)),'DataCite targets a different Zenodo record: '+doi)
    if 'archive_published_at' in d:
        archive=d['archive_published_at']
        require(isinstance(archive,str) and zenodo.get('created')==archive,'native archive publication timestamp drift: '+doi)
        require(meta.get('publication_date')==archive[:10],'native archive publication date drift: '+doi)
        require(v.get('registered')==d['registered_utc'] and any(x.get('dateType')=='Issued' and x.get('date')==archive[:10] for x in v.get('dates',[])),'native DOI date evidence drift: '+doi)


def verify(registrations,fetch=read_public):
    def one(row):
        slug,d=row
        doi=d['doi'];m=re.fullmatch(r'10[.]5281/zenodo[.]([1-9][0-9]*)',doi)
        require(m is not None,'not a versioned Zenodo DOI: '+slug)
        rid=m[1]
        z='https://zenodo.org/api/records/'+rid
        c='https://api.datacite.org/dois/'+doi
        require(d['archive_api']==z and d['registry_api']==c,'registry endpoints differ from exact version DOI: '+slug)
        validate(d,fetch(z),fetch(c))
        return slug
    with ThreadPoolExecutor(max_workers=4) as pool:
        verified=tuple(pool.map(one,sorted(registrations.items())))
    print('PASS native Publication and exact archive artifacts:',', '.join(verified))
    return verified
