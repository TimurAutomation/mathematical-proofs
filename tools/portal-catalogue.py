"""Canonical catalogue presentation shared by native build and loopback preview."""
from html import escape as E

def card(slug,date_html,discipline,heading_html,summary,links_html,topics_html):
    return '<li data-work="'+E(slug)+'"><div class="paper-date">'+date_html+'</div><div><p class="discipline">'+E(discipline)+'</p><h3>'+heading_html+'</h3><p class="summary">'+E(summary)+'</p><div class="paper-links">'+links_html+'</div>'+topics_html+'</div></li>'

def topic_details(label,body,*,parent=False):
    if parent:return '<div class="paper-topics"><h2>'+E(label)+'</h2>'+body+'</div>'
    return '<details class="catalogue-topics"><summary>'+E(label)+'</summary>'+body+'</details>'

def topic_group(slug,parent_html,parent_search,rows):
    """rows is a sequence of (unescaped scientific title, rendered heading link)."""
    return '<div class="topic-catalogue-group"><p class="topic-parent">'+parent_html+'</p>'+''.join('<div class="topic-catalogue-row" data-topic-work="'+E(slug)+'" data-search-parent="'+E(parent_search)+'" data-search-title="'+E(title)+'"><h3>'+heading+'</h3></div>' for title,heading in rows)+'</div>'
