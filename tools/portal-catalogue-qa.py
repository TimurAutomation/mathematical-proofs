"""Verify both actual catalogue views against the complete canonical work registry."""
from collections import Counter
from html.parser import HTMLParser
from urllib.parse import urlsplit,unquote
from pathlib import PurePosixPath
import posixpath, copy, re

class Catalogue(HTMLParser):
    def __init__(self,body):
        super().__init__(convert_charrefs=True)
        self.cards=[];self.topics=[];self.card=None;self.topic=None
        self.heading=False;self.counts={};self.button=None
        self.feed(body)
    def handle_starttag(self,t,attrs):
        a=dict(attrs)
        if t=='li' and 'data-work' in a:
            self.card={'work':a['data-work'],'href':None,'topics':[]}
            self.cards.append(self.card)
        if t=='div' and 'data-topic-work' in a:
            self.topic={'work':a['data-topic-work'],'href':None}
            self.topics.append(self.topic)
        if t=='h3':self.heading=True
        if t=='a':
            if self.heading and self.card is not None:self.card['href']=a.get('href')
            if self.heading and self.topic is not None:self.topic['href']=a.get('href')
            if self.card is not None and 'topic-link' in a.get('class','').split():self.card['topics'].append(a.get('href'))
        if t=='button' and a.get('data-catalogue-mode') in ('works','topics'):
            self.button=a['data-catalogue-mode']
            assert self.button not in self.counts,('duplicate catalogue tab',self.button)
            self.counts[self.button]=''
    def handle_data(self,s):
        if self.button is not None:self.counts[self.button]+=s
    def handle_endtag(self,t):
        if t=='h3':
            self.heading=False
            self.topic=None
        if t=='li':self.card=None
        if t=='button':self.button=None

def route(cur,href):
    assert isinstance(href,str) and href,('missing catalogue link',cur)
    u=urlsplit(href)
    assert not (u.scheme or u.netloc or u.query or u.fragment),('catalogue must link to site reader',cur,href)
    path=posixpath.normpath(posixpath.join(posixpath.dirname(cur),unquote(u.path)))
    assert not path.startswith(('../','/')),('catalogue route escaped site',cur,href)
    return path

def expected(works,manifest,index):
    # Never use the generated catalogue as the only source of truth.
    by_work={w['id']:w for w in index['works']}
    assert len(by_work)==len(index['works']) and set(by_work)==set(works),'publications projection lost or duplicated a work'
    expected_topics={}
    for s,w in works.items():
        for t in w.get('topics') or []:
            p=s+'/'+t['slug']+'/index.html'
            assert p not in expected_topics,('duplicate canonical topic route',p)
            expected_topics[p]=(s,t)
    actual={t['path']:t for t in manifest['topic_pages']}
    assert len(actual)==len(manifest['topic_pages']) and set(actual)==set(expected_topics),'topic page projection lost or duplicated a canonical topic'
    for p,(s,t) in expected_topics.items():
        row=actual[p]
        assert row['work']==s and row['results']==t['results'] and row['title']==t['title'] and row['context']==t['context'] and row['source_commit']==t['source_commit'] and row['release_tag']==t['source_tag'] and row['statement_hashes']==t['statement_hashes'],('topic projection changed scientific identity',p)
    return by_work

def check_home(cur,body,works,manifest,index):
    by_work=expected(works,manifest,index)
    page=Catalogue(body)
    lang='en' if cur=='index.html' else cur.split('/')[0]
    def reader(s):
        w=by_work[s];u=w['reader_pages'].get(lang) or w['reader_pages']['en']
        assert u.startswith(index['site']),('nonportal reader route',s,u)
        p=u[len(index['site']):]
        return p+'index.html' if p.endswith('/') else p
    expected_cards=Counter((s,reader(s)) for s in works)
    actual_cards=Counter((c['work'],route(cur,c['href'])) for c in page.cards)
    assert actual_cards==expected_cards,(cur,'Publications missing, duplicated or misrouted',expected_cards-actual_cards,actual_cards-expected_cards)
    topics=Counter()
    for c in page.cards:
        s=c['work'];paths=[s+'/'+t['slug']+'/index.html' for t in works[s].get('topics') or []]
        assert Counter(route(cur,h) for h in c['topics'])==Counter(paths),(cur,s,'publication card topic links incomplete or duplicated')
        topics.update((s,p) for p in (paths or [reader(s)]))
    actual_topics=Counter((t['work'],route(cur,t['href'])) for t in page.topics)
    assert actual_topics==topics,(cur,'Topics missing, duplicated or misrouted',topics-actual_topics,actual_topics-topics)
    for name,n in [('works',len(works)),('topics',sum(topics.values()))]:
        assert page.counts.get(name,'').strip().endswith(' · '+str(n)),(cur,name,'catalogue count mismatch')
    return len(page.cards),len(page.topics)

def loss_regression(body,works,manifest,index):
    """Negative controls derived from actual current rendered public data."""
    slug=next(k for k,w in works.items() if w.get('topics'))
    key=re.escape(slug)
    card=re.search(r'<li data-work="'+key+r'">.*?</li>',body,re.S)
    topic=re.search(r'<div class="topic-catalogue-row" data-topic-work="'+key+r'".*?</div>',body,re.S)
    assert card and topic
    def denied(name,html,mm=manifest):
        try:check_home('index.html',html,works,mm,index)
        except AssertionError:return name
        raise AssertionError('unsafe catalogue accepted: '+name)
    wrong=re.sub(r'href="[^"]+"','href="'+slug+'/index.html"',topic[0],count=1)
    assert wrong!=topic[0]
    missing=copy.deepcopy(manifest);missing['topic_pages'].pop()
    return [
        denied('lost article',body[:card.start()]+body[card.end():]),
        denied('lost topic',body[:topic.start()]+body[topic.end():]),
        denied('duplicate topic',body[:topic.start()]+topic[0]+body[topic.start():]),
        denied('wrong topic destination',body[:topic.start()]+wrong+body[topic.end():]),
        denied('lost canonical topic route',body,missing),
    ]
