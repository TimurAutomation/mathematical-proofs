"""Offline regression around exact GitHub and Zenodo first-publication chronology."""
import copy,importlib

sch=importlib.import_module('portal-scholarly')
native=importlib.import_module('portal-native-type-sync')


def verify_cases():
    day='2026-12-18'
    archive='2026-12-18T20:39:35.313368+00:00'
    github_day='2026-12-19T13:00:00Z'
    same_day='2026-12-18T23:45:00Z'
    tag='v1.0.0'
    github=[{'tag':tag,'published_at':github_day}]
    doi='10.5281/zenodo.25325754'
    concept='10.5281/zenodo.25325753'
    cfg={'slug':'fixture','public':day,'tag':tag}
    publication={'state':'findable','resource_type':'publication','archive_published_at':archive}
    assert sch.first_work_time({**cfg,'registration':publication},github)==archive
    assert sch.first_work_time({**cfg,'registration':publication},[{'tag':tag,'published_at':same_day}])==archive
    assert sch.first_work_time(cfg,[{'tag':tag,'published_at':same_day}])==same_day
    assert sch.first_work_time({**cfg,'slug':'domination'},[
        {'tag':'v1','published_at':'2026-12-18T12:00:00Z'},
        {'tag':'v3','published_at':same_day},
    ])==same_day
    failures=[
        (cfg,github),
        ({**cfg,'registration':{**publication,'state':'draft'}},github),
        ({**cfg,'registration':{**publication,'archive_published_at':None}},github),
        ({**cfg,'registration':{**publication,'archive_published_at':'2026-12-18T20:39:35'}},github),
        ({**cfg,'registration':{**publication,'archive_published_at':'2026-12-17T20:39:35Z'}},github),
        ({**cfg,'registration':publication},[{'tag':tag,'published_at':'2026-12-18T20:39:35Z'}]),
    ]
    for wrong,history in failures:
        try:sch.first_work_time(wrong,history)
        except ValueError:pass
        else:raise AssertionError(('accepted unverified chronology',wrong,history))
    registered='2026-12-18T20:39:36.000Z'
    d={**publication,'doi':doi,'concept_doi':concept,'registered_utc':registered,
       'title':'Fixture','version':'1.0.0','assets':[{'name':'Fixture.pdf','size':7,'zenodo_checksum':'md5:fixture'}]}
    z={'id':25325754,'doi':doi,'conceptdoi':concept,'status':'published','created':archive,
       'metadata':{'title':'Fixture','version':'1.0.0','publication_date':day,'resource_type':{'type':'publication'}},
       'files':[{'key':'Fixture.pdf','size':7,'checksum':'md5:fixture'}]}
    dc={'data':{'id':doi,'attributes':{'doi':doi,'state':'findable','version':'1.0.0','titles':[{'title':'Fixture'}],
        'relatedIdentifiers':[{'relationType':'IsVersionOf','relatedIdentifier':concept}],
        'types':{'resourceTypeGeneral':'Text'},'url':'https://zenodo.org/records/25325754',
        'registered':registered,'dates':[{'dateType':'Issued','date':day}]}}}
    native.validate(d,z,dc)
    wrongs=[
        ({**z,'created':'2026-12-18T20:39:00+00:00'},dc),
        ({**z,'metadata':{**z['metadata'],'publication_date':'2026-12-19'}},dc),
    ]
    modified=copy.deepcopy(dc);modified['data']['attributes']['dates'][0]['date']='2026-12-19'
    wrongs.append((z,modified))
    for bad_z,bad_dc in wrongs:
        try:native.validate(d,bad_z,bad_dc)
        except ValueError:pass
        else:raise AssertionError('accepted false native chronology evidence')
    print('PASS 14 portal first-publication chronology controls')


if __name__=='__main__':verify_cases()
