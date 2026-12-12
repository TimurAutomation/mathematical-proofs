import copy, importlib
g=importlib.import_module('portal-live-pr-qa')
m=g.m
e={'id':'test','revision':1,'date':'2026-12-10','state':'proof','visibility':'published','publication_date':'2026-12-10','owner_approval':'synthetic-test','text':{'en':{k:'test' for k in m.FIELDS}},'evidence':[{'label':'test','url':'https://github.com/example/example/blob/'+'a'*40+'/x','sha256':'a'*64}]}
old={'notes':[],'research':[e]}
next={**e,'revision':2}
assert g.compare(old,{'notes':[],'research':[e,next]})==[next]
for new in ({'notes':[],'research':[]},{'notes':[],'research':[{**e,'state':'hypothesis'}]},{'notes':['changed'],'research':[e,next]}):
    try:g.compare(old,new)
    except ValueError:pass
    else:raise AssertionError('history mutation accepted')
print('PASS: append accepted; deletion, historic edit and unrelated legacy note edit rejected')
