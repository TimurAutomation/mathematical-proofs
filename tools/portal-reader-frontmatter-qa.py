"""Offline regression for reviewed Markdown reader front matter and release PDF identity."""
import importlib

discovery=importlib.import_module('portal-discovery')
integrity=importlib.import_module('portal-integrity')
scholarly=importlib.import_module('portal-scholarly')


def verify_cases():
    name='Exact-Released-Title.pdf'
    c={'slug':'sample','english_only':True,'reader_abstract':'lead_or_summary',
       'reader_section':'Main results','summary':'Reviewed summary.',
       'pdfs':{name:name,'Proof-Supplement-I.en.pdf':'Proof-Supplement-I.en.pdf'},'primary_pdf':name}
    result='### 1. Statement\n\nExact result.\n\n[Proof]('+name+'#page=1).'
    words='# Article\n\nExact lead.\n\n## Keywords\n\nword list\n\n## Main results\n\n'+result+'\n\n## Scope\nExcluded.'
    logit='# Article\n\n## Main results\n\n'+result+'\n\n## Keywords\nExcluded.'
    assert discovery.reader_sections(c,'en',words)==('Exact lead.',result)
    assert discovery.reader_sections(c,'en',logit)==('Reviewed summary.',result)
    assert discovery.article_pdf(c)==name
    legacy={k:v for k,v in c.items() if k not in ('reader_abstract','primary_pdf')}
    old='# Article\n\n## Abstract\n\nLegacy abstract.\n\n## Main results\n\n'+result+'\n\n## Scope\nExcluded.'
    assert discovery.reader_sections(legacy,'en',old)==('Legacy abstract.',result)
    assert discovery.article_pdf({**legacy,'pdfs':{'Article.en.pdf':'Article.en.pdf'}})=='Article.en.pdf'
    item={'repository':'https://example.test/work','work':{'name':'Fixture','encoding':{'contentUrl':'https://example.test/reader/'+name}}}
    row={'id':'work','repository':item['repository'],'current_publication':{
        'assets':[{'name':name,'url':'https://example.test/releases/'+name}],
        'landing_url':'https://example.test/reader/','release_tag':'v1.0.0','release_url':'https://example.test/tag','doi':None}}
    assert '[PDF](https://example.test/releases/'+name+')' in integrity.catalogue_table({'projects':[row]},{'works':[item]})
    for cfg,lang,src in [
        (c,'en',old),(c,'ru',words),({**c,'english_only':False},'en',words),
        (c,'en',words+'\n## Main results\nDuplicate.'),({**c,'summary':''},'en',logit),
        ({**c,'reader_section':'Scope'},'en',words),(c,'en','# Article\n\n## Main results\n'),
    ]:
        try:discovery.reader_sections(cfg,lang,src)
        except ValueError:pass
        else:raise AssertionError(('accepted wrong released front matter',cfg,lang,src))
    for wrong in ('Missing.pdf','../'+name,'Proof-Supplement-I.en.pdf'):
        try:discovery.article_pdf({**c,'primary_pdf':wrong})
        except ValueError:pass
        else:raise AssertionError(('accepted wrong primary PDF',wrong))
    try:integrity.catalogue_table({'projects':[row]},{'works':[{**item,'work':{'name':'Fixture','encoding':{'contentUrl':'https://example.test/reader/Missing.pdf'}}}]})
    except ValueError:pass
    else:raise AssertionError('accepted PDF not present in the release')
    print('PASS 17 released-reader front matter and canonical PDF controls')

    font=r'\fontsize{11}{13}\selectfont'
    assert scholarly.abstract_md(r'\begin{abstract}'+font+r'We obtain \(1/3\).\end{abstract}','sample','en')=='We obtain $1/3$.'
    try:scholarly.abstract_md(r'\begin{abstract}Text. '+font+r'\end{abstract}','sample','en')
    except AssertionError:pass
    else:raise AssertionError('unexpected in-body printing command entered abstract')
    typed=discovery.compact_heading('3','Theorem 3 — <em>Title</em>')
    assert typed=='<span class="result-title">Theorem 3 — <em>Title</em></span>'
    assert discovery.compact_heading('3','3. Theorem 3 — <em>Title</em>')==typed
    assert 'result-number' in discovery.compact_heading('2','2. <em>Title</em>')
    assert 'Theorem 2' in discovery.compact_heading('7','Theorem 2 — Part II')
    try:discovery.compact_heading('2','3. Wrong positional number')
    except AssertionError:pass
    else:raise AssertionError('a changed positional number slipped through')
    assert set(discovery.ARTICLE_RESEARCH_NOTES)=={'en','ru','es','ja','zh-Hans','zh-Hant'}
    assert discovery.ARTICLE_RESEARCH_NOTES['en']=='Ongoing research notes'
    print('PASS 9 editorial controls: typography, scientific numbering, notes labels')



if __name__=='__main__':verify_cases()
