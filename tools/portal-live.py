"""Research view of the existing dated Notes stream; no article or DOI creation."""
from datetime import date
from fractions import Fraction
from pathlib import Path
import hashlib, html, json, re

UI={
'en':('Research in progress','Problem','Result','Remaining question','Verification','Original interval','Before','Current interval','Change in bounds','Original interval closed','History','Evidence','No research updates approved for this view yet.','Preliminary bounds','Working proof','Formalization in progress','Hypothesis','Working research','Updated','pp','Scope','English'),
'ru':('Текущие исследования','Задача','Результат','Оставшееся препятствие','Проверка','Исходный интервал','Было','Текущий интервал','Изменение границ','Устранено исходного разрыва','История','Основания','Пока нет одобренных обновлений исследований.','Предварительные границы','Рабочее доказательство','Идёт формализация','Гипотеза','Рабочее исследование','Обновлено','п.п.','Область','Английский'),
'es':('Investigación en curso','Problema','Resultado','Pregunta pendiente','Verificación','Intervalo inicial','Anterior','Intervalo actual','Cambio de cotas','Intervalo inicial cerrado','Historial','Evidencia','Aún no hay actualizaciones autorizadas.','Cotas preliminares','Demostración en revisión','Formalización en curso','Hipótesis','Investigación','Actualizado','pp','Alcance','Inglés'),
'ja':('進行中の研究','問題','結果','残る課題','検証','初期区間','以前','現在の区間','境界の変化','初期区間の縮小','履歴','根拠','承認済みの研究更新はまだありません。','暫定的な境界','検討中の証明','形式化中','仮説','研究中','更新','pt','範囲','英語'),
'zh-Hans':('进行中的研究','问题','结果','剩余问题','验证','初始区间','之前','当前区间','界的变化','初始区间缩减','历史','依据','暂无获准发布的研究更新。','初步界','待审证明','形式化进行中','猜想','研究中','更新','百分点','范围','英语'),
'zh-Hant':('進行中的研究','問題','結果','剩餘問題','驗證','初始區間','之前','目前區間','界的變化','初始區間縮減','歷史','依據','尚無獲准發布的研究更新。','初步界','待審證明','形式化進行中','猜想','研究中','更新','百分點','範圍','英語')}
KEYS=('heading','problem','result','remaining','verification','original','before','current','change','closure','history','evidence','empty','bounds','proof','formalizing','hypothesis','research','updated','pp','scope','english')
STATES={'bounds','proof','formalizing','hypothesis','research'}
DRAFT={'en':'Unpublished local draft','ru':'Неопубликованный локальный черновик','es':'Borrador local no publicado','ja':'未公開のローカル草稿','zh-Hans':'未公开的本地草稿','zh-Hant':'未公開的本地草稿'}
HEX=re.compile(r'[0-9a-f]{64}')
SLUG=re.compile(r'[a-z0-9][a-z0-9-]{0,100}')
PUBLIC_SOURCE=re.compile(r'https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/blob/[0-9a-f]{40}/[^\s?#]+(?:#[A-Za-z0-9_-]+)?')
FIELDS=('title','problem','result','remaining','verification','scope')
def labels(lang):return dict(zip(KEYS,UI[lang]))
def require(test,message):
    if not test:raise ValueError(message)
def text_value(s):return isinstance(s,str) and bool(s.strip())
def iso(s):return isinstance(s,str) and date.fromisoformat(s).isoformat()==s
def interval(x):
    require(isinstance(x,list) and len(x)==2 and all(isinstance(z,str) for z in x),'exact interval required')
    a,b=map(Fraction,x);require(a<=b,'reversed interval');return a,b
def validate_bounds(b,correction=False):
    require(b['unit'] in ('density','number'),'unsupported unit')
    base=interval(b['original']);now=interval(b['current']);prev=interval(b['before']) if 'before' in b else None
    if b['unit']=='density':require(all(0<=x<=1 for pair in (base,now,*([prev] if prev else [])) for x in pair),'density outside [0,1]')
    require(base[0]<=now[0]<=now[1]<=base[1],'working interval outside original')
    if prev:
        require(base[0]<=prev[0]<=prev[1]<=base[1],'before outside original')
        require(correction or prev[0]<=now[0]<=now[1]<=prev[1],'unexplained regression')
    return base,prev,now
def validate(events,*,private=False,source_root=None,initial=None):
    seen=dict(initial or {});last={k:max(rev for key,rev in seen if key==k) for k,_ in seen}
    require(isinstance(events,list),'research stream must be a list')
    for e in events:
        k=e['id'];rev=e['revision'];require(SLUG.fullmatch(k) and type(rev) is int and rev>=1,'invalid research identity')
        require((k,rev) not in seen and rev==last.get(k,0)+1,'duplicate/non-contiguous revision '+k)
        require(iso(e['date']) and e['state'] in STATES,'invalid date/status')
        require(set(e['text'])<=set(UI) and 'en' in e['text'],'English source summary required')
        for t in e['text'].values():
            require(all(text_value(t.get(f)) for f in FIELDS),'incomplete scientific summary '+k)
            if 'method_steps' in t:require(isinstance(t['method_steps'],list) and 2<=len(t['method_steps'])<=6 and all(text_value(s) for s in t['method_steps']),'invalid proof outline')
        require(e.get('visibility')==('draft' if private else 'published'),'wrong visibility '+k)
        if rev>1:
            old=seen[k,rev-1];require(e['date']>=old['date'],'nonchronological revision')
            if 'bounds' in old and 'bounds' in e:
                require(e['bounds']['unit']==old['bounds']['unit'] and e['bounds']['original']==old['bounds']['original'],'changed baseline')
                require(e['bounds'].get('before')==old['bounds']['current'],'before must match prior revision')
            if 'bounds' in old and 'bounds' not in e:require(text_value(e.get('correction')),'bounds lost without correction')
        if 'bounds' in e:validate_bounds(e['bounds'],text_value(e.get('correction')))
        require(isinstance(e.get('evidence'),list) and e['evidence'],'missing evidence')
        for s in e['evidence']:
            require(HEX.fullmatch(s['sha256']) and text_value(s['label']),'invalid evidence pin')
            if private:
                require(source_root is not None,'private evidence root required')
                name=Path(s['path']);root=source_root.resolve();path=(root/name).resolve()
                require(not name.is_absolute() and path.is_relative_to(root) and path.is_file(),'unsafe/missing private evidence')
                require(hashlib.sha256(path.read_bytes()).hexdigest()==s['sha256'],'stale evidence '+str(name))
            else:
                require('path' not in s and PUBLIC_SOURCE.fullmatch(s.get('url','')),'public evidence must be immutable public source URL')
        if not private:
            require(text_value(e.get('owner_approval')) and iso(e['publication_date']) and e['publication_date']>=e['date'],'missing owner authorization')
        if 'topic' in e:require(SLUG.fullmatch(e['topic']),'invalid topic')
        if 'article' in e:require(SLUG.fullmatch(e['article']),'invalid article')
        if 'pilot' in e:validate_pilot(e['pilot'],e)
        if 'case_table' in e:validate_case_table(e['case_table'],e)
        if 'editorial' in e:
            ctx=e['editorial']
            require(set(ctx)<= {'background','ref','citations','baseline'} and type(ctx['ref']) is int and 0<=ctx['ref']<len(e['evidence']),'invalid editorial source')
            for field in ('background','baseline'):
                if field in ctx:require(set(ctx[field])=={'en','ru'} and all(text_value(v) for v in ctx[field].values()),'invalid localized source text')
            require(isinstance(ctx['citations'],list) and len(ctx['citations'])<=10,'invalid citations')
            for c in ctx['citations']:
                require(set(c)=={'label','url'} and text_value(c['label']) and re.fullmatch(r"https://[^\s<>\"']+",c['url']),'invalid citation link')
        if 'note' in e:
            n=e['note'];require(set(n)=={'level','ru','en','ref'} and n['level'] in ('observation','result','proof') and type(n['ref']) is int and 0<=n['ref']<len(e['evidence']) and all(text_value(n[l]) for l in ('ru','en')),'invalid scientific note')
        if 'reader_brief' in e:
            d=e['reader_brief']
            require(set(d)<= {'ru','en','ref','result_date','date_kind'} and type(d['ref']) is int and 0<=d['ref']<len(e['evidence']),'invalid reader explanation evidence')
            for l in ('en','ru'):
                require(set(d[l])=={'question','meaning','method','next'} and all(text_value(v) or (k=='method' and v=='' and 'note' in e) for k,v in d[l].items()),'incomplete reader explanation')
            require(not d.get('result_date') or iso(d['result_date']) and d['result_date']<=e['date'],'invalid result date')
            require(d.get('date_kind','result') in ('result','finding') and (not d.get('date_kind') or d.get('result_date')),'invalid date kind')
        if 'proof_outline' in e:
            d=e['proof_outline'];require(set(d)=={'en','ru','ref'} and type(d['ref']) is int and 0<=d['ref']<len(e['evidence']),'invalid proof outline evidence')
            require(all(isinstance(d[l],list) and 2<=len(d[l])<=12 and all(text_value(x) for x in d[l]) for l in ('en','ru')),'invalid proof outline content')
        if 'inactive_question' in e:
            d=e['inactive_question'];require(set(d)=={'ref'} and type(d['ref']) is int and 0<=d['ref']<len(e['evidence']) and not e.get('publication_result'),'invalid inactive question evidence')
        if 'comparison_rows' in e:
            d=e['comparison_rows'];require('bounds' in e and isinstance(d,list) and 2<=len(d)<=20,'invalid comparison history')
            for st in d:
                require(set(st)<= {'label','kind','value','date','ref','links'} and st['kind'] in ('external','own','latest') and set(st['label'])=={'en','ru'} and all(text_value(x) for x in st['label'].values()) and type(st['ref']) is int and 0<=st['ref']<len(e['evidence']),'invalid comparison row')
                interval(st['value']);require(not st.get('date') or iso(st['date']) and st['date']<=e['date'],'invalid comparison date')
                require(all(type(i) is int and 0<=i<len(e.get('editorial',{}).get('citations',[])) for i in st.get('links',[])),'invalid comparison source link')
            require(d[-1]['kind']=='latest' and interval(d[-1]['value'])==interval(e['bounds']['current']),'comparison does not match current result')
        if 'highlight' in e:
            h=e['highlight']
            require(set(h)=={'kind','value','summary','ref'} and h['kind'] in ('exact','theorem','partial','ongoing'),'invalid research highlight')
            require(type(h['ref']) is int and 0<=h['ref']<len(e['evidence']),'highlight without evidence')
            for key in ('value','summary'):require(set(h[key])=={'en','ru'} and all(text_value(v) for v in h[key].values()),'invalid bilingual highlight')
            if h['kind']=='exact' and 'bounds' in e:require(interval(e['bounds']['current'])[0]==interval(e['bounds']['current'])[1],'exact highlight with open interval')
        if 'release_delta' in e:
            d=e['release_delta']
            require(not e.get('publication_result') and e.get('article') and set(d)=={'baseline_version','baseline_commit','baseline_ref','result_ref'} and text_value(d['baseline_version']) and re.fullmatch(r'[0-9a-f]{40}',d['baseline_commit']),'invalid article update identity')
            require(all(type(d[k]) is int and 0<=d[k]<len(e['evidence']) for k in ('baseline_ref','result_ref')) and d['baseline_ref']!=d['result_ref'],'missing update evidence')
        if 'preparation' in e:
            d=e['preparation']
            require(set(d)=={'stage','state','ref'} and d['stage'] in ('proof-review','lean','comparator','manuscript','release-review','formal-complete','ready','research') and d['state'] in ('active','paused','planned','complete') and type(d['ref']) is int and 0<=d['ref']<len(e['evidence']),'invalid preparation evidence')
        if 'publication_result' in e:
            pr=e['publication_result']
            require(set(pr)=={'commit','version','ref'} and e.get('article') and re.fullmatch(r'[0-9a-f]{40}',pr['commit']) and text_value(pr['version']),'invalid published result identity')
            require(type(pr['ref']) is int and 0<=pr['ref']<len(e['evidence']),'missing published-result evidence')
        if 'gap_baseline' in e:
            gb=e['gap_baseline'];require('bounds' in e and set(gb)=={'value','ref'} and type(gb['ref']) is int and 0<=gb['ref']<len(e['evidence']),'invalid comparison baseline')
            a,b=interval(gb['value']);x,y=interval(e['bounds']['current']);require(a<=x<=y<=b and a<b,'invalid comparison range')
        if 'portfolio' in e or 'portfolio_parent' in e:
            require(not ('portfolio' in e and 'portfolio_parent' in e),'a theorem cannot be both root and child')
            if 'portfolio_parent' in e:require(SLUG.fullmatch(e['portfolio_parent']) and e['portfolio_parent']!=k,'invalid theorem parent')
            else:
                p=e['portfolio'];require(p['status'] in ('complete','open'),'invalid mathematical status')
                require(set(p)<=({'status','children','formal','formal_stage','queue_tags'} if private else {'status','children','formal','formal_stage'}),'private formal queue metadata forbidden in public records')
                require(p['formal_stage'] in ('author_proof','author_candidate','native_replay','queued','queued_after_pass','accepted_package','related_package_pass','accepted','open'),'invalid formal stage')
                require(isinstance(p['children'],list) and len(set(p['children']))==len(p['children']) and all(SLUG.fullmatch(c) and c!=k for c in p['children']),'invalid theorem children')
                require(set(p['formal'])=={'en','ru'} and all(text_value(v) for v in p['formal'].values()),'invalid separate formal status')
                if p['status']=='complete':require(headline_data(e)['kind'] in ('exact','theorem') and ('bounds' not in e or interval(e['bounds']['current'])[0]==interval(e['bounds']['current'])[1]),'open claim promoted as complete')
        seen[k,rev]=e;last[k]=rev
    return seen

def load(approved,draft_path=None,*,root=None,site_root=None,preview=False):
    public=validate(approved)
    if draft_path:
        require(preview,'private research forbidden in release builds')
        require(not draft_path.resolve().is_relative_to(site_root.resolve()),'private research input must stay outside repository')
        snapshot=json.loads(draft_path.read_text(encoding='utf-8-sig'))
        require(snapshot['schema']=='research-progress/v2','use generalized research-progress/v2')
        public=validate(snapshot['entries'],private=True,source_root=root,initial=public)
    grouped={}
    for (k,_),e in public.items():grouped.setdefault(k,[]).append(e)
    histories=sorted((sorted(rows,key=lambda x:x['revision']) for rows in grouped.values()),key=lambda rows:(rows[-1]['date'],rows[-1]['id']),reverse=True)
    latest={rows[-1]['id']:rows for rows in histories}
    for rows in histories:
        e=rows[-1]; parent=e.get('portfolio_parent')
        if parent:
            require(parent in latest and 'portfolio' in latest[parent][-1] and e['id'] in latest[parent][-1]['portfolio']['children'],'orphan theorem subresult')
        if 'portfolio' in e:
            children=e['portfolio']['children']
            require(all(c in latest and latest[c][-1].get('portfolio_parent')==e['id'] for c in children),'inconsistent theorem child ownership')
            e['_portfolio_children']=[latest[c] for c in children]
    return histories

def esc(x):return html.escape(str(x),quote=True)
def fmt(x,unit):
    if unit=='density':return f'{float(x)*100:.6f}%'
    return str(x)
def pair(a,unit):
    exact=str(a[0]) if a[0]==a[1] else f'[{a[0]}, {a[1]}]'
    return esc(exact)+((' · '+esc(fmt(a[0],unit)+((' – '+fmt(a[1],unit)) if a[0]!=a[1] else ''))) if unit=='density' else '')
def metrics(b,u):
    original,prev,now=validate_bounds(b,True);unit=b['unit']
    vals=[(u['original'],pair(original,unit))]
    if prev:vals.append((u['before'],pair(prev,unit)))
    vals.append((u['current'],pair(now,unit)))
    if prev:
        d=[now[0]-prev[0],now[1]-prev[1]]
        change=' / '.join((f'{float(z)*100:+.9f} '+u['pp']+' ('+str(z)+')') if unit=='density' else ('+' if z>0 else '')+str(z) for z in d)
        vals.append((u['change'],esc(change)))
    if original[1]>original[0]:
        closed=lambda x:100*(1-(x[1]-x[0])/(original[1]-original[0]))
        val=f'{float(closed(now)):.3f}%'
        if prev:val=f'{float(closed(prev)):.3f}% → '+val+f' ({float(closed(now)-closed(prev)):+.3f} '+u['pp']+')'
        vals.append((u['closure'],esc(val)))
    return '<dl class="live-values">'+''.join('<dt>'+esc(k)+'</dt><dd>'+v+'</dd>' for k,v in vals)+'</dl>'

def card(rows,lang,date_display,article_link=None):
    e=rows[-1];u=labels(lang);bodylang=lang if lang in e['text'] else 'en';t=e['text'][bodylang]
    def fields(item):
        a=item['text'].get(lang,item['text']['en'])
        return ''.join('<dt>'+esc(u[k])+'</dt><dd>'+esc(a[k])+'</dd>' for k in ('problem','result','remaining','verification','scope'))
    def evidence(item):
        links=[]
        for s in item['evidence']:
            label=esc(s['label'])
            links.append('<a href="'+esc(s['url'])+'">'+label+'</a>' if item['visibility']=='published' else label+' · <code>'+esc(s['sha256'][:12])+'</code>')
        return '<p class="live-evidence">'+esc(u['evidence'])+': '+' · '.join(links)+'</p>'
    out='<article class="research-note live-result" id="research-'+esc(e['id'])+'" data-stage="'+esc(e['state'])+'"><p class="live-stage">'+esc(u[e['state']])+' · '+date_display(e['date'],lang)+(' · '+esc(DRAFT[lang]) if e['visibility']=='draft' else '')+'</p><div lang="'+bodylang+'"><h3>'+esc(t['title'])+'</h3>'
    if bodylang!=lang:out+='<p class="live-caption" lang="'+lang+'">'+esc(u['english'])+'</p>'
    out+='<dl class="live-fields">'+fields(e)+'</dl></div>'
    if 'bounds' in e:out+=metrics(e['bounds'],u)
    if e.get('correction'):out+='<p lang="en">'+esc(e['correction'])+'</p>'
    if article_link:out+='<p>'+article_link+'</p>'
    out+=evidence(e)
    if len(rows)>1:
        out+='<details class="live-history"><summary>'+esc(u['history'])+' ('+str(len(rows)-1)+')</summary>'
        for old in reversed(rows[:-1]):
            out+='<section><h4>'+date_display(old['date'],lang)+' · '+esc(u[old['state']])+'</h4><dl class="live-fields">'+fields(old)+'</dl>'+ (metrics(old['bounds'],u) if 'bounds' in old else '')+evidence(old)+'</section>'
        out+='</details>'
    return out+'</article>'

# Reader-first presentation. No new mathematical records.
GROUPS={
 'en':('Identifying codes','Domination on graphs','Domination games and enumeration','Semimagic matrices and extremal problems'),
 'ru':('Идентифицирующие коды','Доминирование на графах','Игры и перечисление на графах','Полумагические матрицы и экстремальные задачи'),
 'es':('Códigos identificadores','Dominación en grafos','Juegos y enumeración','Matrices semimágicas y problemas extremales'),
 'ja':('識別符号','グラフの支配','ゲームと数え上げ','半魔方陣と極値問題'),
 'zh-Hans':('识别码','图的支配','博弈与计数','半幻方与极值问题'),
 'zh-Hant':('識別碼','圖的支配','博弈與計數','半幻方與極值問題')}
READER={
 'en':('Back to research','Current result','What remains open','Exact bounds and comparison','Sources and verification','Local research, not a published theorem','Related article','Read research','In this section','No change in the interval'),
 'ru':('Все исследования','Что удалось установить','Что ещё предстоит доказать','Точные границы и сравнение','Источники и проверка','Рабочий результат, не опубликованная теорема','Связанная статья','Читать исследование','В этом разделе','Интервал не изменился'),
 'es':('Volver a la investigación','Resultado actual','Qué falta demostrar','Cotas exactas y comparación','Fuentes y verificación','Resultado de trabajo, no teorema publicado','Artículo relacionado','Leer investigación','En esta sección','Intervalo sin cambios'),
 'ja':('研究一覧に戻る','現在の結果','残る問題','厳密な境界と比較','根拠と検証','未公表の研究結果','関連論文','研究を読む','このページ','区間は不変'),
 'zh-Hans':('返回研究列表','当前结果','待解决的问题','精确界与比较','来源与验证','研究中的结果，非已发表定理','相关文章','阅读研究','本节','区间未变'),
 'zh-Hant':('返回研究列表','目前結果','待解決的問題','精確界與比較','來源與驗證','研究中的結果，非已發表定理','相關文章','閱讀研究','本節','區間未變')}
def group(e):
    k=e['id']
    if k.startswith('m07-') or k=='c14-b7':return 0
    if k.startswith(('c14-','m12-','m13-','m14-','m15-')):return 1
    if k.startswith(('m16-','m18-')):return 2
    if k.startswith(('m20-','m21-')):return 3
    return 4
def route(lang,k):
    return (lang+'/' if lang!='en' else '')+'research/'+k+'/index.html'
def display_pair(bounds,lang):
    a,b=interval(bounds['current'])
    def v(x):
        if bounds['unit']=='density':
            s=f'{float(x)*100:.4f}'.rstrip('0').rstrip('.')
            return s.replace('.',',')+'%' if lang=='ru' else s+'%'
        return str(x)
    return v(a) if a==b else v(a)+' – '+v(b)
def validate_case_table(table,e):
    require(isinstance(table,dict) and set(table)=={'caption','columns','rows'},'invalid scoped table')
    def localized(x):
        require(isinstance(x,dict) and set(x)=={'en','ru'} and all(text_value(v) for v in x.values()),'scoped table requires bilingual text')
    localized(table['caption'])
    cols=table['columns']; rows=table['rows']
    require(isinstance(cols,list) and 2<=len(cols)<=5 and isinstance(rows,list) and 1<=len(rows)<=30,'invalid scoped table dimensions')
    for col in cols:localized(col)
    for row in rows:
        require(set(row)=={'cells','ref'} and type(row['ref']) is int and 0<=row['ref']<len(e['evidence']),'invalid scoped table evidence')
        require(isinstance(row['cells'],list) and len(row['cells'])==len(cols),'invalid scoped table row')
        for cell in row['cells']:localized(cell)

def render_case_table(e,lang):
    table=e.get('case_table')
    if not table:return ''
    l='ru' if lang=='ru' else 'en'
    out='<div class="table-scroll research-note-table research-scoped-table" tabindex="0" lang="'+l+'"><table><caption>'+esc(table['caption'][l])+'</caption><thead><tr>'+''.join('<th scope="col">'+esc(c[l])+'</th>' for c in table['columns'])+'</tr></thead><tbody>'
    for row in table['rows']:
        vals=row['cells']; src=e['evidence'][row['ref']]
        out+='<tr><th scope="row">'+esc(vals[0][l])+'</th>'+''.join('<td>'+esc(c[l])+'</td>' for c in vals[1:-1])+'<td>'+esc(vals[-1][l])
        if e['visibility']=='published':
            out+='<small><a href="'+esc(src['url'])+'">'+esc(labels(lang)['evidence'])+'</a></small>'
        out+='</td></tr>'
    return out+'</tbody></table></div>'

def research_note_details(rows,lang,date_display):
    """Native disclosure: one scientific topic, one current note, no parallel registry."""
    e=rows[-1];u=labels(lang);bl=lang if lang in e['text'] else 'en';t=e['text'][bl]
    out='<details class="research-note-disclosure"><summary>'+esc(('Сравнение и история' if 'bounds' in e or len(rows)>1 else 'Подробнее о результате') if lang=='ru' else ('Comparison and history' if 'bounds' in e or len(rows)>1 else 'Result details'))+'</summary><div class="research-note-body" lang="'+bl+'">'
    if e['visibility']=='draft':out+='<p class="research-note-draft">'+esc(DRAFT[lang])+'</p>'
    out+='<p>'+esc(t['result'])+'</p>'
    if 'bounds' in e:
        b=e['bounds'];base,prev,now=validate_bounds(b,True);unit=b['unit']
        g=gap_info(e)
        if g:base=g[0]
        values=[(u['original'],base)]+([(u['before'],prev)] if prev and prev!=base and prev!=now else [])+[(u['current'],now)]
        headings={'en':('Stage','Lower bound','Upper bound'),'ru':('Этап','Нижняя граница','Верхняя граница'),'es':('Etapa','Cota inferior','Cota superior'),'ja':('段階','下界','上界'),'zh-Hans':('阶段','下界','上界'),'zh-Hant':('階段','下界','上界')}[lang]
        out+='<div class="table-scroll research-note-table" tabindex="0"><table><thead><tr>'+''.join('<th scope="col">'+esc(x)+'</th>' for x in headings)+'</tr></thead><tbody>'
        def cell(x):
            return '<span class="research-note-number">'+esc(fmt(x,unit))+'</span>'+('<small>'+esc(str(x))+'</small>' if unit=='density' else '')
        for i,(label,v) in enumerate(values):
            out+='<tr'+(' class="research-latest"' if i==len(values)-1 else '')+'><th scope="row">'+esc(label)+'</th><td>'+cell(v[0])+'</td><td>'+cell(v[1])+'</td></tr>'
        out+='</tbody></table></div>'
    out+=render_case_table(e,lang)
    for key in ('remaining','verification'):
        out+='<p><strong>'+esc(u[key])+': </strong>'+esc(t[key])+'</p>'
    if len(rows)>1:
        out+='<section class="research-note-prior"><h4>'+esc(u['history'])+'</h4>'
        for prior in reversed(rows[:-1]):
            tt=prior['text'].get(bl,prior['text']['en'])
            out+='<p><strong>'+date_display(prior['date'],lang)+'</strong> · '+esc(tt['result'])+'</p>'
        out+='</section>'
    return out+'</div></details>'

def headline_data(e):
    h=e.get('highlight')
    if h:return h
    if 'bounds' in e:
        _,_,now=validate_bounds(e['bounds'],True)
        if now[0]==now[1]:return {'kind':'exact','value':{'en':str(now[0]),'ru':str(now[0])},'summary':{l:e['text'].get(l,e['text']['en'])['result'] for l in ('en','ru')}}
    return {'kind':'partial','value':{'en':'Research result','ru':'Научный результат'},'summary':{l:e['text'].get(l,e['text']['en'])['result'] for l in ('en','ru')}}
def gap_info(e):
    if 'bounds' not in e:return None
    b=e['bounds'];base,_,now=validate_bounds(b,True)
    if 'gap_baseline' in e:base=interval(e['gap_baseline']['value'])
    elif e.get('pilot',{}).get('comparisons'):base=interval(e['pilot']['comparisons'][0]['before'])
    if base[0]==base[1] or not base[0]<=now[0]<=now[1]<=base[1]:return None
    return base,now,100*(1-(now[1]-now[0])/(base[1]-base[0]))
def compact_percent(q,lang):
    if q==100:return '100%'
    if q>=99.5:return '>99%'
    if 0<q<1:return '<1%'
    return str(round(float(q)))+'%'
def compact_density(x,lang,digits=2):
    return f'{float(x)*100:.{digits}f}'.replace('.',',' if lang=='ru' else '.')+'%'
def compact_interval(pair,unit,lang):
    a,b=pair
    if unit!='density':return str(a) if a==b else str(a)+' – '+str(b)
    if a==b:return compact_density(a,lang)
    for d in (2,3,4):
        x,y=compact_density(a,lang,d),compact_density(b,lang,d)
        if x!=y:return x+' – '+y
    return '≈ '+compact_density(a,lang,2)
def result_tier(e):
    if 'portfolio' in e:
        g=gap_info(e)
        return 0 if e['portfolio']['status']=='complete' or (g and g[2]>=70) else 1
    h=headline_data(e);g=gap_info(e)
    if e['id'] in ('m07-snub','m13-k6','c14-a4','pub-identifying-codes-1','pub-myerson-1','pub-domination-4','pub-domination-6','m15-rect2','m14-seams','m20-f5-affine','m20-saturation170','m19-menger','m21-all-divisors','m21-three-hit') or (g and g[2]>=70):return 0
    if re.match(r'^m15-(?:demand-\d+x|length-)',e['id']) or e['id'].startswith('m20-group-values-') or re.match(r'^pub-myerson-(?:[2-9]|1[0-2])$',e['id']) or e['id'] in ('pub-grid-domination-parameters-1','pub-grid-domination-parameters-2','pub-grid-domination-parameters-4','pub-grid-domination-parameters-8'):
        return 3
    if h['kind'] in ('exact','theorem'):return 1
    return 2
DOMAINS={
 'codes':('Идентифицирующие и локализующие коды','Identifying and locating codes'),
 'domination':('Доминирование на решётках','Grid domination'),
 'recursive':('Перфорированные и рекурсивные графы','Perforated and recursive graphs'),
 'matrices':('Перестановочные матрицы','Permutation matrices'),
 'residue':('Разбиения на классы вычетов','Residue-class partitions'),
 'games':('Игры доминирования','Domination games')
}
def domain(e):
    k=e['id']
    if k.startswith(('m07-','c14-','pub-identifying-codes-')):return 'codes'
    if k.startswith(('m12-','m13-','m14-','m15-','pub-grid-domination-parameters-')):return 'domination'
    if k.startswith(('m17-','m18-','m19-','pub-domination-')):return 'recursive'
    if k.startswith(('m20-','pub-myerson-')):return 'matrices'
    if k.startswith('m21-'):return 'residue'
    if k.startswith('m16-'):return 'games'
    return 'other'
def domain_name(k,lang):return DOMAINS.get(k,('Другие исследования','Other research'))[lang!='ru']
def candidate(e):return e['id'] in ('c14-a4','m21-all-divisors','m21-three-hit') and e.get('portfolio',{}).get('status')=='complete'
def related_roots(e,histories):
    k=e['id']
    rows=[r[-1] for r in histories if not r[-1].get('portfolio_parent') and r[-1]['id']!=k and domain(r[-1])==domain(e)]
    def rank(x):
        j=x['id']
        return (j not in ('pub-myerson-1','pub-domination-4','m17-masks','m19-menger','m07-snub','m12-exact-41','m21-all-divisors'),k.split('-')[0]!=j.split('-')[0],result_tier(x),j)
    return sorted(rows,key=rank)[:6]
def notes_heading(lang):
    return {'ru':'Научные заметки','en':'Research notes','es':'Notas de investigación','ja':'研究ノート','zh-Hans':'研究笔记','zh-Hant':'研究筆記'}[lang]
def unreleased_projection(histories):
    """Remove article-covered results from the notes view, without changing history.
    A new result under a published parent becomes its own research note.
    An article association alone never means the result has been published."""
    import copy
    rows=copy.deepcopy(histories)
    latest={r[-1]['id']:r for r in rows}
    covered={k for k,r in latest.items() if r[-1].get('publication_result')}
    active=[]
    for r in rows:
        e=r[-1];k=e['id']
        if k in covered or e.get('inactive_question'):continue
        parent=e.get('portfolio_parent')
        if parent in covered:
            original=latest[parent][-1]
            e.pop('portfolio_parent')
            if not e.get('article'):e['article']=original['article']
            h=headline_data(e)
            complete=h['kind'] in ('exact','theorem') and ('bounds' not in e or interval(e['bounds']['current'])[0]==interval(e['bounds']['current'])[1])
            e['portfolio']={'status':'complete' if complete else 'open','formal_stage':'author_proof' if complete else 'open','children':[],'formal':{'ru':e['text'].get('ru',e['text']['en'])['verification'],'en':e['text']['en']['verification']}}
            # Related scope alone is not a publication delta; only source-backed
            # release_delta may place the entry in the updates category.
        if 'portfolio' in e:
            e['portfolio']['children']=[c for c in e['portfolio']['children'] if c not in covered]
            e['_portfolio_children']=[latest[c] for c in e['portfolio']['children']]
        active.append(r)
    return active
def note_kind(e):
    if e.get('release_delta'):return 'update'
    if e.get('portfolio',{}).get('status')=='complete' and not candidate(e):return 'result'
    # Candidates are not completed results; keep them distinguishable.
    if e.get('portfolio',{}).get('status')=='complete' and candidate(e):return 'candidate'
    return 'research'
def note_kind_name(kind,lang):
    return {'result':('Теоремы и точные результаты','Theorems and exact results'),'update':('Обновления к статьям','Article updates'),'candidate':('Предлагаемые теоремы','Proposed theorems'),'research':('Текущие исследования','Research in progress')}[kind][lang!='ru']
def preparation_label(e,lang):
    l='ru' if lang=='ru' else 'en'
    explicit=e.get('preparation')
    names={'proof-review':('Проверка доказательства','Proof review'),'lean':('Формализация в Lean','Lean formalization'),'comparator':('Проверка Comparator','Comparator verification'),'manuscript':('Подготовка статьи','Manuscript preparation'),'release-review':('Проверка материалов статьи','Manuscript review'),'formal-complete':('Lean и Comparator: проверено','Lean and Comparator verified'),'ready':('Готово к выпуску','Ready for release'),'research':('Математическое исследование','Mathematical research')}
    if explicit:
        label=names[explicit['stage']][l!='ru']
        suffix={'paused':(' · на паузе',' · paused'),'planned':(' · предстоит',' · planned'),'complete':(' · завершено',' · complete'),'active':('','')}
        if explicit['stage'] not in ('formal-complete','ready'):label+=suffix[explicit['state']][l!='ru']
        return label
    stage=e.get('portfolio',{}).get('formal_stage','open')
    if stage in ('accepted','accepted_package'):return names['formal-complete'][l!='ru']
    if stage in ('queued','queued_after_pass'):return ('Формализация и проверка запланированы','Formalization and verification planned')[l!='ru']
    if stage=='native_replay':return ('Вычислительная проверка пройдена','Computational verification completed')[l!='ru']
    if stage in ('author_proof','author_candidate'):return ('Доказательство подготовлено','Proof prepared')[l!='ru']
    return names['research'][l!='ru']
def preparation_detail(e,lang):
    l='ru' if lang=='ru' else 'en'
    explicit=e.get('preparation',{});stage=explicit.get('stage')
    if stage in ('lean','comparator','proof-review'):
        return ('Фаза I — доказательство и проверка','Phase I — proof and verification')[l!='ru']
    if stage in ('manuscript','release-review','ready'):
        return ('Фаза II — подготовка публикации','Phase II — publication preparation')[l!='ru']
    if e.get('portfolio',{}).get('formal_stage') in ('accepted','accepted_package'):
        return ('Формальные материалы готовы к научной приёмке и оформлению.','Formal materials are ready for scientific acceptance and manuscript preparation.')[l!='ru']
    return ''
def catalogue(histories,lang,cur,relative,date_display):
    l='ru' if lang=='ru' else 'en'
    tr=lambda a,b:a if l=='ru' else b
    visible=[r for r in histories if not r[-1].get('portfolio_parent') and not r[-1].get('publication_result')]
    all_rows={r[-1]['id']:r[-1] for r in histories}
    if not visible:return ''
    options=''.join('<option value="'+k+'">'+esc(domain_name(k,l))+'</option>' for k in DOMAINS if any(domain(r[-1])==k for r in visible))
    categories=('result','update','candidate','research')
    out='<p class="research-catalogue-intro">'+tr('Новые результаты, продолжения опубликованных работ и исследования, которые ещё развиваются. Опубликованные теоремы находятся в публикациях и темах.','New results, continuations of published work and ongoing research. Published theorems are listed under Publications and Topics.')+'</p>'
    out+='<div class="research-filters" hidden><label>'+tr('Направление','Field')+'<select data-research-filter="domain"><option value="">'+tr('Все направления','All fields')+'</option>'+options+'</select></label><label>'+tr('Тип записи','Entry type')+'<select data-research-filter="status"><option value="">'+tr('Все записи','All entries')+'</option>'+''.join('<option value="'+k+'">'+esc(note_kind_name(k,l))+'</option>' for k in categories if any(note_kind(r[-1])==k for r in visible))+'</select></label><p class="research-filter-count" aria-live="polite"></p></div>'
    for kind in categories:
        rs=sorted((r for r in visible if note_kind(r[-1])==kind),key=lambda r:(result_tier(r[-1]),-float(gap_info(r[-1])[2]) if gap_info(r[-1]) else 0,r[-1]['id']))
        if not rs:continue
        out+='<section class="research-group achievement-group" data-note-kind="'+kind+'"><h3 lang="'+l+'">'+esc(note_kind_name(kind,l))+' <span data-research-group-count>'+str(len(rs))+'</span></h3><ul class="research-list">'
        for r in rs:
            e=r[-1]; h=headline_data(e); bl=lang if lang in e['text'] else 'en';t=e['text'][bl]; g=gap_info(e);p=e.get('portfolio',{})
            url=esc(relative(cur,route(lang,e['id'])))
            kicker=reader_status(e,l) if p else research_stage(e,l)
            status=''
            if kind=='update':
                kicker=tr('Обновление · ','Update · ')+kicker
            brief=e.get('reader_brief',{});b=brief.get(l,{})
            date=brief.get('result_date',e['date'])
            date_label=research_date_label(brief,l)+date_display(date,l)
            if p.get('children'):status=tr('Связанных результатов: ','Related results: ')+str(len(p['children']))
            keys=[e['id'],t['title'],t['problem'],h['summary'][l],visible_value(e,l),date,status,b.get('question',''),b.get('meaning',''),e.get('_article_title',{}).get(l,'')]
            ctx=e.get('editorial',{})
            if ctx:keys += [ctx.get('background',{}).get(l,'')]+[c['label'] for c in ctx['citations']]
            for c in p.get('children',[]):
                x=all_rows[c]; tt=x['text'].get(l,x['text']['en']);hh=headline_data(x)
                keys.extend([c,tt['title'],hh['value'][l],hh['summary'][l]])
            attrs=' data-research-domain="'+domain(e)+'" data-research-status="'+kind+'" data-research-search="'+esc(' '.join(keys))+'"'
            out+='<li class="research-note research-entry achievement-entry" id="research-'+esc(e['id'])+'"'+attrs+'><a class="research-row achievement-row" href="'+url+'"><span class="achievement-main" lang="'+l+'"><span class="achievement-kicker">'+esc(kicker)+'</span><span class="research-row-title" lang="'+bl+'">'+esc(t['title'])+'</span><span class="achievement-description">'+esc(b.get('meaning',h['summary'][l]))+'</span><span class="achievement-status">'+date_label+(' · '+esc(status) if status else '')+'</span></span><span class="achievement-metric" lang="'+l+'"><strong>'+esc(visible_value(e,l))+'</strong>'
            if g:
                base,now,closed=g
                out+='<span class="achievement-gap">'+esc(compact_percent(closed,l))+' '+esc(tr('исходного разрыва закрыто','of original gap closed'))+'</span><span class="achievement-track" aria-hidden="true"><span style="width:'+str(float(closed))+'%"></span></span><small>'+esc(tr('Исходно: ','Initially: ')+compact_interval(base,e['bounds']['unit'],l))+'</small>'
            out+='</span></a>'
            if kind=='update' and e.get('_article_title') and e.get('_article_home'):
                out+='<p class="research-card-source">'+tr('Дополняет статью: ','Extends the paper: ')+'<a href="'+esc(relative(cur,e['_article_home'][lang]))+'">'+esc(e['_article_title'][l])+'</a> · '+esc(e['release_delta']['baseline_version'])+'</p>'
            out+='</li>'
        out+='</ul></section>'
    return out
def portfolio_status(e,lang):
    p=e.get('portfolio')
    if not p:return ''
    l='ru' if lang=='ru' else 'en'
    label=('Математическая постановка решена' if l=='ru' else 'Mathematical statement resolved') if p['status']=='complete' else ('Общая постановка остаётся открытой' if l=='ru' else 'General statement remains open')
    return '<p class="research-reader-meta"><strong>'+esc(label)+'</strong> · '+esc(p['formal'][l])+'</p>'

def portfolio_subresults(e,lang,date_display):
    children=e.get('_portfolio_children',[])
    if not children:return ''
    l='ru' if lang=='ru' else 'en'
    title='Связанные вопросы и результаты' if l=='ru' else 'Related questions and results'
    out='<section id="research-subresults"><h2>'+esc(title)+' ('+str(len(children))+')</h2>'
    def subgroup(rows):
        k=rows[-1]['id']
        if re.match(r'^m15-demand-\d+x',k):return 1
        if k.startswith('m15-length-'):return 2
        if k.startswith('m20-group-values-'):return 3
        if re.match(r'^m14-width\d+$',k):return 4
        return 0
    headers={1:('All-demand formulas for fixed rectangles','Точные формулы для фиксированных прямоугольников при всех целых q≥3'),2:('All-length laws for fixed width and demand','Точные законы для всех длин при фиксированных ширине и спросе'),3:('Evaluated finite abelian groups','Вычисленные типы конечных абелевых групп'),4:('Exact fixed-width torus laws','Точные формулы для фиксированной ширины тора')}
    prev=None
    for rows in sorted(children,key=lambda rows:(subgroup(rows),rows[-1]['id'])):
        g=subgroup(rows)
        if g!=prev and g in headers:out+='<h3>'+esc(headers[g][l=='ru'])+'</h3>'
        prev=g
        x=rows[-1]; t=x['text'].get(l,x['text']['en']);h=headline_data(x)
        out+='<details class="research-technical" id="subresult-'+esc(x['id'])+'"><summary><strong>'+esc(t['title'])+'</strong> · '+esc(h['value'][l])+'</summary><div class="research-subresult-content"><p>'+esc(t['result'])+'</p>'
        out+=note_paragraph(x,l,date_display)
        if t['scope']!=t['result']:out+='<p>'+esc(t['scope'])+'</p>'
        out+=render_case_table(x,lang)
        check=editorial_text(t['verification'])
        if check:out+='<p class="research-proof-detail">'+esc(check)+'</p>'
        if len(rows)>1:
            for prior in reversed(rows[:-1]):
                pt=prior['text'].get(l,prior['text']['en'])
                out+='<p><strong>'+date_display(prior['date'],lang)+'</strong> · '+esc(prior.get('note',{}).get(l,pt['result']))+'</p>'
        out+='</div></details>'
    return out+'</section>'

def scientific_metric(e,lang):
    l='ru' if lang=='ru' else 'en'
    tr=lambda a,b:a if l=='ru' else b
    g=gap_info(e);p=e.get('portfolio',{})
    if g and g[2]>0:
        base,now,closed=g
        txt=tr('разрыва между литературными границами закрыто','of the gap between literature bounds closed') if 'gap_baseline' in e else tr('разрыва между исходными границами закрыто','of the gap between initial bounds closed')
        return '<p class="research-gain"><strong>'+esc(compact_percent(closed,l))+'</strong> '+esc(txt)+'</p>'
    return ''

def formal_short(e,lang):
    l='ru' if lang=='ru' else 'en'
    stage=e.get('portfolio',{}).get('formal_stage','open')
    names={'accepted':('Lean и Comparator: проверено','Lean and Comparator verified'),'accepted_package':('Формальные материалы проверены','Formal materials verified'),'related_package_pass':('Формальные материалы статьи','Formal materials in the paper'),'queued_after_pass':('Предыдущая версия проверена; новая формализуется','Previous version verified; successor in formalization queue'),'queued':('Подготовлено к формализации в Lean','Prepared for Lean formalization'),'native_replay':('Независимая вычислительная проверка','Independent computational verification'),'author_candidate':('Авторское доказательство · формальная проверка','Author proof · formal verification'),'author_proof':('Кандидат доказательства' if candidate(e) else 'Авторское доказательство','Proof candidate' if candidate(e) else 'Author proof'),'open':('','')}
    return names.get(stage,names['open'])[l!='ru']

def visible_value(e,lang):
    l='ru' if lang=='ru' else 'en'
    if 'bounds' in e:
        b=e['bounds'];now=interval(b['current'])
        return (str(now[0])+' · '+compact_density(now[0],l) if now[0]==now[1] and b['unit']=='density' else compact_interval(now,b['unit'],l))
    return headline_data(e)['value'][l]

def select_comparison_rows(items, signature, day, role, published=lambda x:False):
    """One final own numerical checkpoint per known day; keep published and external anchors."""
    out=[]
    for item in items:
        if role(item)=='own' and not published(item) and not day(item):
            continue
        if out and role(item) in ('own','latest') and role(out[-1])=='own' and not published(out[-1]):
            if day(item) and day(item)==day(out[-1]):
                out[-1]=item;continue
            if signature(item)==signature(out[-1]):
                if role(item)=='latest':out[-1]=item
                continue
        out.append(item)
    return out

def research_nav(out, available):
    # Section existence determines navigation, including direct HTML without JS.
    return re.sub(r'<a href="#(abstract|results|verification|history|materials)">[^<]*</a>',
                  lambda m:m.group(0) if m[1] in available else '',out)

def scientific_history(rows,l,date_display):
    """Keep actual scientific notes and dated distinct non-numeric outcomes, not process logs."""
    if len(rows)<2:return ''
    latest=rows[-1];items={}
    for old in rows:
        n=old.get('note')
        if n:
            value=editorial_text(n[l])
            if not value or (old is latest and n['level']=='result'):continue
        elif old is latest or 'bounds' in latest or latest.get('pilot') or old['date']==latest['date']:
            continue
        else:
            t=old['text'].get(l,old['text']['en'])
            value=editorial_text(t['result'])
            if value==editorial_text(latest['text'].get(l,latest['text']['en'])['result']):continue
        if not value:continue
        values=items.setdefault(old['date'],[])
        if value not in values:values.append(value)
    if not items:return ''
    return ''.join('<div class="research-history-day"><h3>'+date_display(day,l)+'</h3>'+''.join('<p>'+esc(v)+'</p>' for v in values)+'</div>' for day,values in sorted(items.items(),reverse=True))

def comparison_table(e,lang,exact=False,date_display=None,history=()):
    if 'bounds' not in e:return ''
    l='ru' if lang=='ru' else 'en';tr=lambda a,b:a if l=='ru' else b
    b=e['bounds'];base,prev,now=validate_bounds(b,True);g=gap_info(e)
    if g:base=g[0]
    previous_record=None
    for old in reversed(history[:-1]):
        if 'bounds' not in old:continue
        earlier=interval(old['bounds']['current'])
        if earlier!=now:
            if prev is None or prev==now:prev=earlier
            if earlier==prev:previous_record=old
            break
    pairs=[(tr('Исходные границы','Initial bounds'),base,'external')]
    if prev and prev!=base and prev!=now:pairs.append((tr('Предыдущие границы','Previous bounds'),prev,'own'))
    pairs.append((tr('Наш результат','Our result'),now,'latest'))
    custom=e.get('comparison_rows')
    if custom:
        custom=select_comparison_rows(custom,lambda s:interval(s['value']),lambda s:s.get('date'),lambda s:s['kind'])
        pairs=[(st['label'][l],interval(st['value']),st['kind']) for st in custom]
    elif len(pairs)>2:
        current_day=e.get('reader_brief',{}).get('result_date')
        if not previous_record or previous_record['date']==current_day:pairs.pop(1)
    scale=(min(z for _,v,_ in pairs for z in v),max(z for _,v,_ in pairs for z in v))
    def fmtv(x):return str(x) if exact or b['unit']!='density' else compact_density(x,l,3)
    out='<div class="table-scroll research-bounds research-trajectory '+('research-exact' if exact else 'research-visual')+'" tabindex="0"><table><thead><tr><th scope="col">'+tr('Этап','Stage')+'</th><th scope="col">'+tr('Нижняя','Lower')+'</th><th scope="col">'+tr('Верхняя','Upper')+'</th>'+('' if exact else '<th scope="col" class="interval-column">'+tr('Интервал','Interval')+'</th>')+'</tr></thead><tbody>'
    for i,(label,v,kind) in enumerate(pairs):
        heading=esc(label) if custom or kind!='external' else baseline_heading(e,l)
        day=custom[i].get('date') if custom else e.get('reader_brief',{}).get('result_date') if kind=='latest' and e.get('reader_brief',{}).get('date_kind')!='finding' else None
        if custom and custom[i].get('links'):
            refs=e['editorial']['citations'];heading+='<small class="research-inline-sources">'+' · '.join('<a href="'+esc(refs[j]['url'])+'">'+esc(refs[j]['label'].split(' / ')[l!='ru'] if ' / ' in refs[j]['label'] else refs[j]['label'])+'</a>' for j in custom[i]['links'])+'</small>'
        if not custom and kind=='own':
            heading=esc(tr('Наша предыдущая оценка','Our previous bound'))
            if previous_record:heading+='<small>'+esc(tr('Запись от ','Recorded '))+(date_display(previous_record['date'],l) if date_display else esc(previous_record['date']))+'</small>'
        if not custom and kind=='latest' and prev==now:heading=esc(tr('Текущая оценка (без изменения)','Current bound (unchanged)'))
        if day:heading+='<small>'+(date_display(day,l) if date_display else esc(day))+'</small>'
        out+='<tr class="research-'+('latest' if kind=='latest' else 'external' if kind=='external' else 'previous')+'"><th scope="row">'+heading+'</th>'+''.join('<td>'+esc(fmtv(z))+('<small>'+esc(str(z))+'</small>' if custom and not exact and b['unit']=='density' and len(str(z))<=15 else '')+'</td>' for z in v)
        if not exact:out+='<td class="interval-column">'+interval_mark([str(z) for z in v],scale,kind)+'</td>'
        out+='</tr>'
    return out+'</tbody></table></div>'

def editorial_text(value):
    # Remove process commentary, never mathematical qualifications or exact scope.
    for old,new in (
      ('В исходном реестре зафиксировано ',''),
      ('Авторское математическое доказательство в зафиксированном источнике; независимая научная и полная формальная приёмка отдельно.','Математическое доказательство автора.'),
      ('Локальное аналитическое доказательство и конечный сертификат; независимая научная и полная формальная приёмка отдельно.','Аналитическое доказательство с конечным сертификатом.'),
      ('Локальное аналитическое доказательство; проверенные арифметические леммы не заменяют полное доказательство Lean.','Аналитическое доказательство; арифметические леммы формализованы.'),
      ('; формальная приёмка и публикация отдельно.','.'),
      ('; формальная приёмка отсутствует.','.'),
      ('; полной формальной приёмки нет.','.'),
      ('; не публикация.','.'),
      ('; полной формальной приёмки нет','.'),
      ('Формальная приёмка учитывается отдельно.',''),
      ('Formal acceptance is tracked separately.',''),
      ('; no claim of external peer review, publication or priority.','.'),
      ('; independent full formal acceptance not established here.','.'),
    ):value=value.replace(old,new)
    return value.strip()

def citations(e,lang):
    refs=e.get('editorial',{}).get('citations',[])
    return '<ul class="resource-list research-citations">'+''.join('<li><a href="'+esc(c['url'])+'">'+esc(c['label'].split(' / ')[lang!='ru'] if ' / ' in c['label'] else c['label'])+'</a></li>' for c in refs)+'</ul>' if refs else ''
def prior_context(e,lang,related=''):
    l='ru' if lang=='ru' else 'en';ctx=e.get('editorial')
    if not ctx and not related:return ''
    out='<div class="research-lineage">'
    if ctx:out+='<p>'+esc(ctx['background'][l])+'</p>'
    if ctx and ctx['citations']:
        refs=ctx['citations']
        if e.get('comparison_rows'):
            linked={j for st in e['comparison_rows'] for j in st.get('links',[])}
            refs=[c for i,c in enumerate(refs) if i not in linked]
        elif e['id']=='m07-snub':refs=[c for c in refs if 'Sniper' not in c['label']]
        elif 'bounds' in e or e.get('pilot',{}).get('trajectory'):refs=[]
        if refs:out+='<p class="research-inline-sources">'+ ' · '.join('<a href="'+esc(c['url'])+'">'+esc(c['label'].split(' / ')[l!='ru'] if ' / ' in c['label'] else c['label'])+'</a>' for c in refs)+'</p>'
    if related:
        d=e.get('release_delta')
        label=('Дополняет опубликованную статью' if l=='ru' else 'Extends the published paper') if d else ('Связанная статья' if l=='ru' else 'Related paper')
        out+='<div class="research-associated"><strong>'+label+(' · '+esc(d['baseline_version']) if d else '')+'</strong>'+related+'</div>'
    return out+'</div>'
def baseline_heading(e,lang):
    l='ru' if lang=='ru' else 'en';ctx=e.get('editorial',{})
    label=ctx.get('baseline',{}).get(l,'Исходный интервал' if l=='ru' else 'Initial interval')
    refs=ctx.get('citations',[])
    if len(refs)==1:return '<a href="'+esc(refs[0]['url'])+'">'+esc(label)+'</a>'
    if refs:
        return esc(label)+'<small class="research-inline-sources">'+' · '.join('<a href="'+esc(c['url'])+'">'+esc(c['label'].split(' / ')[lang!='ru'] if ' / ' in c['label'] else c['label'])+'</a>' for c in refs)+'</small>'
    return esc(label)
def reader_status(e,lang):
    l='ru' if lang=='ru' else 'en';tr=lambda a,b:a if l=='ru' else b
    if candidate(e):return tr('Предлагаемая теорема','Proposed theorem')
    if e.get('portfolio',{}).get('status')=='complete':return tr('Точное решение' if headline_data(e)['kind']=='exact' else 'Теорема','Exact solution' if headline_data(e)['kind']=='exact' else 'Theorem')
    return tr('Научная заметка' if e.get('highlight',{}).get('kind')!='ongoing' else 'Исследовательская задача','Research note' if e.get('highlight',{}).get('kind')!='ongoing' else 'Research question')
def article_intro(e,lang,date_display,related):
    l='ru' if lang=='ru' else 'en';tr=lambda a,b:a if l=='ru' else b
    b=e.get('reader_brief',{}).get(l,{})
    t=e['text'].get(l,e['text']['en'])
    out='<div class="research-article-intro"><p>'+esc(b.get('question',t['problem']))+'</p>'
    return out+'</div>'
def result_explanation(e,lang):
    l='ru' if lang=='ru' else 'en';b=e.get('reader_brief',{}).get(l,{})
    return '<p class="research-explanation">'+esc(b['meaning'])+'</p>' if b else '<p>'+esc(headline_data(e)['summary'][l])+'</p>'
def proof_explanation(e,lang,expanded=False):
    l='ru' if lang=='ru' else 'en';b=e.get('reader_brief',{}).get(l,{})
    d=e.get('proof_outline',{}).get(l,[])
    out='<ol class="research-argument">'+''.join('<li>'+esc(x)+'</li>' for x in d)+'</ol>' if d else '<p>'+esc(b['method'])+'</p>' if b and b.get('method') else ''
    if d:
        src=e['evidence'][e['proof_outline']['ref']]
        href=src.get('url') if e['visibility']=='published' else e.get('_private_proof_href')
        if href:
            label=('Текст научной заметки' if l=='ru' else 'Research note text') if e['visibility']=='published' else ('Открыть исходный материал' if l=='ru' else 'Read the source record')
            out+='<p class="resource-links research-proof-source"><a href="'+esc(href)+'">'+label+'</a></p>'
    return out
def next_explanation(e,lang):
    l='ru' if lang=='ru' else 'en';b=e.get('reader_brief',{}).get(l,{})
    if not b or b['next']==b['question']:return ''
    return '<p class="research-next">'+esc(b['next'])+'</p>'
def research_date_label(b,l):
    if b.get('date_kind')=='finding':return 'Уточнение от ' if l=='ru' else 'Finding dated '
    if b.get('result_date'):return 'Результат от ' if l=='ru' else 'Result dated '
    return 'Запись от ' if l=='ru' else 'Note dated '

def note_paragraph(e,l,date_display):
    n=e.get('note')
    if not n:return ''
    text='' if n['level']=='result' or n[l]==e['text'][l]['result'] else '<strong>'+date_display(e['date'],l)+'</strong> · '+esc(n[l])
    src=e['evidence'][n['ref']];href=src.get('url') if e['visibility']=='published' else e.get('_private_note_href')
    if href and href!=e.get('_private_proof_href'):
        text+=(' · ' if text else '')+'<a href="'+esc(href)+'">'+('Материал заметки' if l=='ru' else 'Note source')+'</a>'
    return '<p class="research-note-update">'+text+'</p>' if text else ''

def result_date_line(e,lang,date_display):
    l='ru' if lang=='ru' else 'en';b=e.get('reader_brief',{});d=b.get('result_date')
    label=research_date_label(b,l)
    return '<span class="research-result-date">'+esc(label)+date_display(d or e['date'],l)+'</span>'
def theorem_reader(rows,lang,date_display,related='',back='',siblings='',math_render=None):
    e=rows[-1];l='ru' if lang=='ru' else 'en';tr=lambda a,b:a if l=='ru' else b
    t=e['text'].get(l,e['text']['en']);h=headline_data(e);p=e['portfolio'];complete=p['status']=='complete'
    def para(s):
        s=editorial_text(s)
        return '<p>'+esc(s)+'</p>' if s else ''
    available=[]
    def sec(k,label,body):
        if not body.strip():return ''
        available.append(k);return '<section id="'+k+'"><h2>'+esc(label)+'</h2>'+body+'</section>'
    nav=[('abstract',tr('Задача','Problem')),('results',tr('Результаты','Results')),('verification',tr('Доказательство','Proof') if complete else tr('Метод','Method')),('history',tr('История','History')),('materials',tr('Источники','Sources'))]
    status=reader_status(e,l);short=preparation_label(e,l)
    out='<div class="breadcrumb">'+back+'</div><article class="manuscript pilot-reader theorem-reader" lang="'+l+'"><header class="paper-header"><p class="discipline">'+esc(domain_name(domain(e),l))+'</p><h1>'+esc(t['title'])+'</h1><div class="paper-byline theorem-byline"><strong>'+esc(status)+'</strong>'+(' <span>·</span> '+tr('Статья ','Paper ')+esc(e['publication_result']['version']) if e.get('publication_result_current') else '')+'</div>'
    out+='</header><div id="reading-nav-start" aria-hidden="true"></div><nav class="article-nav research-article-nav" aria-label="'+esc(tr('Разделы','Sections'))+'">'+''.join('<a href="#'+k+'">'+esc(v)+'</a>' for k,v in nav)+'<a href="#all" class="all-sections" data-full-label="'+esc(tr('Читать целиком','Read in full'))+'" data-compact-label="'+esc(tr('По разделам','By section'))+'">'+esc(tr('Читать целиком','Read in full'))+'</a></nav><div class="paper-layout" id="all"><div class="paper-text">'
    result=result_date_line(e,l,date_display)+'<p class="research-big-bound">'+esc(visible_value(e,l))+'</p>'+scientific_metric(e,l)+result_explanation(e,l)+prior_context(e,l,related)+comparison_table(e,l,date_display=date_display,history=rows)
    if t['result'] not in (h['summary'][l],e.get('reader_brief',{}).get(l,{}).get('meaning')) and len(t['result'])<1400 and not (e.get('reader_brief') and e.get('bounds') and complete):result+=para(t['result'])
    if t.get('method_steps') and not e.get('reader_brief'):
        result+='<h3>'+tr('Идея доказательства','Proof idea')+'</h3><ol class="research-method-flow">'+''.join('<li>'+esc(s)+'</li>' for s in t['method_steps'])+'</ol>'
    if e.get('case_table'):result+=render_case_table(e,l)
    result+=note_paragraph(e,l,date_display)+next_explanation(e,l)
    if not complete and not e.get('reader_brief'):result+='<h3>'+tr('Открытая часть','Open part')+'</h3>'+para(t['remaining'])
    result+=portfolio_subresults(e,l,date_display)
    if 'bounds' in e:
        result+='<details class="research-exact-disclosure"><summary>'+tr('Точные дроби','Exact fractions')+'</summary>'+comparison_table(e,l,True,date_display,history=rows)+'<div class="research-copy"><button type="button" class="copy-research" data-copied="'+tr('Скопировано','Copied')+'" data-fail="'+tr('Не удалось скопировать','Copy failed')+'">'+tr('Копировать таблицу','Copy table')+'</button><span class="copy-status" aria-live="polite"></span></div></details>'
    problem=article_intro(e,l,date_display,related)
    if not e.get('reader_brief') and t['scope'] not in (t['problem'],t['result'],h['summary'][l]):problem+=para(t['scope'])
    out+=sec('abstract',tr('Задача','Problem'),problem)
    out+=sec('results',tr('Результаты','Results'),result)
    proof=proof_explanation(e,l,True)
    if t.get('method_steps') and not e.get('proof_outline'):proof+='<h3>'+tr('Основные шаги','Main proof steps')+'</h3><ol>'+''.join('<li>'+esc(s)+'</li>' for s in t['method_steps'])+'</ol>'
    if len(t['result'])>=1400:proof+=para(t['result'])
    out+=sec('verification',tr('Доказательство','Proof') if complete else tr('Метод исследования','Method'),proof)
    out+=sec('history',tr('История исследования','Research history'),scientific_history(rows,l,date_display))
    used={c['url'] for c in e.get('editorial',{}).get('citations',[])}
    if e.get('proof_outline') and e['visibility']=='published':used.add(e['evidence'][e['proof_outline']['ref']]['url'])
    if e.get('note') and e['visibility']=='published':used.add(e['evidence'][e['note']['ref']]['url'])
    materials=''
    if e['visibility']=='published':
        materials=''.join('<p><a href="'+esc(s['url'])+'">'+esc(s['label'])+'</a></p>' for s in e['evidence'] if s['url'] not in used)
    out+=sec('materials',tr('Источники','Sources'),materials)
    out+='</div><aside class="paper-aside">'
    if short and e.get('publication_result'):out+='<div class="aside-block"><h2>'+tr('Подготовка публикации','Publication preparation')+'</h2><p>'+esc(short)+'</p></div>'

    if siblings:out+='<div class="aside-block research-other"><h2>'+tr('Связанные исследования','Related research')+'</h2>'+siblings+'</div>'
    return research_nav(out+'</aside></div></article>',available)

def reader(rows,lang,date_display,related='',back='',siblings='',math_render=None):
    if 'pilot' in rows[-1]:
        return pilot_reader(rows,lang,date_display,related,back,siblings,math_render)
    if 'portfolio' in rows[-1]:return theorem_reader(rows,lang,date_display,related,back,siblings,math_render)
    if rows[-1].get('portfolio_parent'):
        import copy
        e=copy.deepcopy(rows[-1])
        exact=headline_data(e)['kind'] in ('exact','theorem') and ('bounds' not in e or interval(e['bounds']['current'])[0]==interval(e['bounds']['current'])[1])
        e['portfolio']={'status':'complete' if exact else 'open','children':[],'formal_stage':'open','formal':{'ru':e['text']['ru']['verification'],'en':e['text']['en']['verification']}}
        return theorem_reader([*rows[:-1],e],lang,date_display,related,back,siblings,math_render)
    e=rows[-1];u=labels(lang); v=READER[lang]; bl=lang if lang in e['text'] else 'en';t=e['text'][bl]
    def prose(item,key):
        l=lang if lang in item['text'] else 'en'
        return '<p lang="'+l+'">'+esc(item['text'][l][key])+'</p>'
    def sources(item):
        return ''.join('<li><a href="'+esc(s['url'])+'">'+esc(s['label'])+'</a></li>' for s in item['evidence'] if item['visibility']=='published')
    sections=[('research-problem',u['problem']),('research-result',v[1]),('research-remaining',v[2]),('research-verification',v[4])]
    out='<article class="research-reader"><div class="breadcrumb">'+back+'</div><header class="research-reader-header"><p class="research-reader-meta">'+esc(research_stage(e,lang))+' · '+date_display(e['date'],lang)+'</p><h1 lang="'+bl+'">'+esc(t['title'])+'</h1></header><div class="research-reader-layout"><div class="research-prose">'
    out+=portfolio_status(e,lang)
    out+='<section id="research-problem"><h2>'+esc(u['problem'])+'</h2>'+prose(e,'problem')+'</section>'
    out+='<section id="research-result"><h2>'+esc(v[1])+'</h2>'
    if 'bounds' in e:
        out+='<p class="research-big-bound">'+esc(compact_interval(interval(e['bounds']['current']),e['bounds']['unit'],lang))+'</p>'
    elif e.get('highlight'):out+='<p class="research-big-bound">'+esc(e['highlight']['value']['ru' if lang=='ru' else 'en'])+'</p>'
    out+=prose(e,'result')+note_paragraph(e,bl if bl in ('ru','en') else 'en',date_display)+render_case_table(e,lang)
    if 'bounds' in e:
        base,prev,now=validate_bounds(e['bounds'],True)
        if prev and prev==now:out+='<p class="research-small">'+esc(v[9])+'</p>'
        out+='<details class="research-technical"><summary>'+esc(v[3])+'</summary>'+metrics(e['bounds'],u)+'</details>'
    out+='</section>'
    sub=portfolio_subresults(e,lang,date_display)
    if sub:
        out+=sub
        sections.insert(2,('research-subresults','Доказанные подрезультаты' if lang=='ru' else 'Proved subresults'))
    out+='<section id="research-remaining"><h2>'+esc(v[2])+'</h2>'+prose(e,'remaining')+'</section>'
    out+='<section id="research-verification"><h2>'+esc(v[4])+'</h2>'+prose(e,'verification')+prose(e,'scope')
    if sources(e):out+='<ul class="resource-list">'+sources(e)+'</ul>'
    if e.get('correction'):out+='<p lang="en">'+esc(e['correction'])+'</p>'
    out+='</section>'
    if len(rows)>1:
        out+='<section id="research-history"><h2>'+esc(u['history'])+'</h2>'
        for old in reversed(rows[:-1]):
            out+='<details class="research-technical"><summary>'+date_display(old['date'],lang)+' · '+esc(u[old['state']])+'</summary>'+prose(old,'result')+prose(old,'remaining')+prose(old,'verification')+(metrics(old['bounds'],u) if 'bounds' in old else '')+('<ul>'+sources(old)+'</ul>' if sources(old) else '')+'</details>'
        out+='</section>';sections.append(('research-history',u['history']))
    out+='</div><aside class="research-reader-aside"><nav aria-label="'+esc(v[8])+'"><h2>'+esc(v[8])+'</h2>'+''.join('<a href="#'+k+'">'+esc(s)+'</a>' for k,s in sections)+'</nav>'
    if related:out+='<div class="aside-block"><h2>'+esc(v[6])+'</h2>'+related+'</div>'
    if siblings:out+='<div class="aside-block"><h2>'+esc(u['heading'])+'</h2>'+siblings+'</div>'
    return out+'</aside></div></article>'
# Optional evidence-backed research narrative. The five-topic pilot uses this
# projection of the existing event; it is not a new independent registry.
PILOT_UI={
 'en':('Starting point in the literature','What we have achieved','Before / now','Current stage documented since','Research documented from','Latest reviewed checkpoint','Still unresolved','Why this is difficult','Research timeline','Original source','Our current result','Remaining interval','Initial gap closed','Exact values','What is being verified','Source records','Latest dated evidence','Selected checkpoints, not the complete history.','Literature review is bounded; no claim of worldwide priority.','Example widths','Scope of comparison','Percentage points','Review recorded on'),
 'ru':('С чего начиналось исследование','Что изменилось благодаря нашей работе','Было → стало','Текущая стадия зафиксирована с','Исследование зафиксировано с','Последний проверенный этап','Что осталось нерешённым','Почему это сложно','Ход исследования','Исходный источник','Наш текущий результат','Оставшийся разрыв','Сокращение исходного разрыва','Точные значения','Что сейчас проверяется','Источники и основания','Последняя датированная запись','Выбранные ключевые этапы, а не полная история.','Обзор литературы ограничен; мировой приоритет не заявляется.','Примеры ширин','Область сравнения','п.п.','Обзор зафиксирован')}
def pilot_text(obj,lang):
    return obj.get(lang,obj['en'])
def validate_pilot(p,e):
    require(set(p['text'])=={'en','ru'},'pilot narrative requires en/ru')
    for t in p['text'].values():
        require(all(text_value(t.get(k)) for k in ('prior','contribution','difficulty','verification','scope')),'incomplete pilot narrative')
    require(iso(p['documented_from']) and iso(p['stage_since']) and p['documented_from']<=p['stage_since']<=e['date'],'invalid stage chronology')
    require(isinstance(p['timeline'],list) and p['timeline'],'missing chronology')
    refs=len(e['evidence'])
    def refcheck(x):require(type(x) is int and 0<=x<refs,'missing evidence reference')
    for key in ('baseline_ref','current_ref','stage_ref'):refcheck(p[key])
    last=p['documented_from']
    for m in p['timeline']:
        require(iso(m['date']) and last<=m['date']<=e['date'],'unordered milestone')
        require(m['kind'] in ('literature','bounds','proof','formalizing','obstacle'),'invalid milestone')
        require(set(m['title'])=={'en','ru'} and set(m['body'])=={'en','ru'} and all(text_value(s) for s in (*m['title'].values(),*m['body'].values())),'incomplete milestone')
        refcheck(m['ref']);last=m['date']
    for s in p['literature']:
        require(re.fullmatch(r'https://(?:doi\.org/10\.[^\s<>]+|arxiv\.org/abs/[0-9.]+(?:v[0-9]+)?|github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/blob/[0-9a-f]{40}/[^\s<>?#]+)',s['url']) and text_value(s['label']),'invalid literature link')
    for c in p['comparisons']:
        a,b=interval(c['before']);x,y=interval(c['after']);require(0<=a<=x<=y<=b<=1,'non-nested density comparison')
        require(set(c['label'])=={'en','ru'},'missing comparison label')
        refcheck(c['ref'])
    require(bool(p['comparisons']),'missing comparison')
    if 'bounds' in e:
        require(p['comparisons'][0]['after']==e['bounds']['current'],'pilot current bound differs from event')
    if 'trajectory' in p:
        tracks=p['trajectory']; require(isinstance(tracks,list) and bool(tracks),'missing trajectory')
        for trk in tracks:
            require(set(trk['label'])=={'en','ru'},'missing trajectory label')
            steps=trk['steps']; require(len(steps)>=3,'missing historical result')
            for st in steps:
                a,b=interval(st['value']);require(0<=a<=b<=1,'invalid historical density')
                require(set(st['label'])=={'en','ru'} and st['kind'] in ('external','own','latest'),'invalid historical label')
                require(not st.get('date') or (iso(st['date']) and st['date']<=e['date']),'invalid historical date')
                refcheck(st['ref'])
            require(steps[0]['kind']=='external' and steps[-1]['kind']=='latest','trajectory boundary identity')
            require(steps[-1]['value']==p['comparisons'][tracks.index(trk) if len(tracks)>1 else 0]['after'],'trajectory latest mismatch')
        require(all(len(t['steps'])==len(tracks[0]['steps']) for t in tracks),'unaligned trajectory')
        for t in p['text'].values():
            require(text_value(t.get('method')),'missing mathematical method')
            if 'method_steps' in t:require(isinstance(t['method_steps'],list) and len(t['method_steps'])>=3 and all(text_value(x) for x in t['method_steps']),'invalid method chronology')
            if 'method_titles' in t:require(len(t['method_titles'])==len(t.get('method_steps',[])) and all(text_value(x) for x in t['method_titles']),'method labels do not match steps')
            if 'publication_next' in t:require(text_value(t['publication_next']),'empty publication next step')
        if 'formulas' in p:
            require(isinstance(p['formulas'],list) and 1<=len(p['formulas'])<=6,'invalid research formulas')
            for f in p['formulas']:require(set(f['label'])=={'en','ru'} and all(text_value(x) for x in f['label'].values()) and text_value(f.get('tex')) and len(f['tex'])<=500,'invalid research formula')


def research_stage(e,lang):
    state=e['state']
    if lang=='ru':return {'bounds':'Поиск точного значения','formalizing':'Формализация в Lean','proof':'Проверка доказательства','hypothesis':'Проверка гипотезы','research':'Исследование'}[state]
    if lang=='en':return {'bounds':'Finding the exact value','formalizing':'Lean formalization','proof':'Proof verification','hypothesis':'Testing a conjecture','research':'Research'}[state]
    return labels(lang)[state]

def interval_scale(track):
    values=[z for st in track['steps'] for z in interval(st['value'])]
    return min(values),max(values)
def interval_mark(value,scale,kind):
    a,b=interval(value);lo,hi=scale
    require(lo<=a<=b<=hi,'interval outside plotted scale')
    def coord(z):return 5+90*float((z-lo)/(hi-lo)) if hi>lo else 50
    x,y=coord(a),coord(b)
    cls='interval-mark '+('interval-external' if kind=='external' else 'interval-latest' if kind=='latest' else 'interval-own')
    out='<svg class="'+cls+'" viewBox="0 0 100 16" preserveAspectRatio="none" aria-hidden="true" focusable="false"><path class="interval-axis" d="M5 8H95"/>'
    if a==b:out+='<path class="interval-point" d="M'+f'{x:.6f}'+' 3V13"/>'
    else:
        out+='<path class="interval-range" d="M'+f'{x:.6f}'+' 8H'+f'{y:.6f}'+'"/>'
        for q in (x,y):out+='<path class="interval-end" d="M'+f'{q:.6f}'+' 4V12"/>'
    return out+'</svg>'

def pilot_reader(rows,lang,date_display,related='',back='',siblings='',math_render=None):
    e=rows[-1];p=e['pilot'];pl=lang if lang=='ru' else 'en';ru=pl=='ru';u=labels(pl);t=e['text'][pl];n=p['text'][pl]
    def tr(a,b):return a if ru else b
    def dt(d):return date_display(d,pl)
    def para(s):return '<p>'+esc(s)+'</p>'
    available=[]
    def section(k,title,body):
        if not body.strip():return ''
        available.append(k);return '<section id="'+k+'"><h2>'+esc(title)+'</h2>'+body+'</section>'
    def exact(x):return str(Fraction(x))
    def fmt(x):
        s=f'{float(Fraction(x))*100:.3f}'
        return (s.replace('.',',') if ru else s)+'%'
    def pair(values):return fmt(values[0]) if values[0]==values[1] else fmt(values[0])+' – '+fmt(values[1])
    def delta(c):
        a,b=interval(c['before']);x,y=interval(c['after'])
        if a==b:return '—'
        z=100*(1-(y-x)/(b-a))
        return compact_percent(z,pl)
    def label(c):return pilot_text(c['label'],pl)
    def sources():
        return '<ol class="resource-list scholarly-references">'+''.join('<li><a href="'+esc(s['url'])+'">'+esc(s['label'])+'</a></li>' for s in p['literature'])+'</ol>'
    def evidence_link(i):
        s=e['evidence'][i];text=s['label'].split(' / ')[0 if ru or ' / ' not in s['label'] else 1]
        return '<a href="'+esc(s['url'])+'">'+esc(text)+'</a>' if e['visibility']=='published' else esc(text)
    def step_name(st,index,total):
        if index==total-1:return tr('Наш результат','Our result')
        if st['kind']=='external':return e.get('editorial',{}).get('baseline',{}).get(pl,pilot_text(st['label'],pl))
        return tr('Наша статья','Our paper') if pilot_text(st['label'],'en')=='Our paper' else tr('Наш промежуточный результат','Our intermediate result')
    def distinct_indices(tracks):
        steps=tracks[0]['steps']
        return select_comparison_rows(list(range(len(steps))),lambda i:[t['steps'][i]['value'] for t in tracks],lambda i:steps[i].get('date'),lambda i:steps[i]['kind'],lambda i:pilot_text(steps[i]['label'],'en')=='Our paper')
    def table(exact_mode=False):
        if 'trajectory' not in p:
            return ''
        cols=[tr('Этап','Stage'),tr('Нижняя граница','Lower bound'),tr('Верхняя граница','Upper bound')]
        tracks=p['trajectory']; visual=not exact_mode and len(tracks)==1
        if len(tracks)>1:
            cols=[tr('Этап','Stage')]+[pilot_text(track['label'],pl) for track in tracks]
        elif visual:
            cols.append(tr('Интервал','Interval'))
        def val(x):
            return exact(x) if exact_mode else fmt(x)
        def pairval(v):
            return val(v[0]) if v[0]==v[1] else val(v[0])+' – '+val(v[1])
        scale=interval_scale(tracks[0]) if visual else None
        header=''.join('<th scope="col"'+(' class="interval-column"' if visual and i==len(cols)-1 else '')+'>'+esc(c)+('<small>'+esc(fmt(scale[0])+' – '+fmt(scale[1]))+'</small>' if visual and i==len(cols)-1 else '')+'</th>' for i,c in enumerate(cols))
        out='<div class="table-scroll research-bounds research-trajectory'+(' research-exact' if exact_mode else ' research-visual' if visual else '')+'" tabindex="0"><table><thead><tr>'+header+'</tr></thead><tbody>'
        for i in distinct_indices(tracks):
            step=tracks[0]['steps'][i]
            latest=i==len(tracks[0]['steps'])-1
            date_label=dt(step['date']) if step.get('date') else ''
            heading=baseline_heading(e,pl) if step['kind']=='external' and e.get('editorial') else esc(step_name(step,i,len(tracks[0]['steps'])))
            if step['kind']=='external' and e['id']=='m07-snub':
                refs=e.get('editorial',{}).get('citations',[])
                heading=next(('<a href="'+esc(c['url'])+'">Sniper</a>' for c in refs if 'Sniper' in c['label']),heading)
            if step['kind']=='own':
                href=e.get('_article_href') if pilot_text(step['label'],'en')=='Our paper' else '#history'
                if href and pilot_text(step['label'],'en')=='Our paper':heading='<a href="'+esc(href)+'">'+heading+'</a>'
            if date_label:heading+='<small>'+date_label+'</small>'
            values=step['value'] if len(tracks)==1 else [pairval(track['steps'][i]['value']) for track in tracks]
            if len(tracks)==1:values=[val(z) for z in values]
            out+='<tr'+(' class="research-latest"' if latest else ' class="research-external"' if step['kind']=='external' else '')+'><th scope="row">'+heading+'</th>'+''.join('<td>'+('<strong>'+esc(z)+'</strong>' if latest else esc(z))+'</td>' for z in values)
            if visual:out+='<td class="interval-column">'+interval_mark(step['value'],scale,step['kind'])+'</td>'
            out+='</tr>'
        return out+'</tbody></table></div>'
    def graph():
        tracks=p.get('trajectory',[])
        if not tracks:return ''
        out='<div class="research-graphs"><h3>'+esc(tr('Изменение границ','Evolution of bounds'))+'</h3>'
        for track in tracks:
            lo,hi=interval_scale(track)
            out+='<figure class="interval-figure">'
            if len(tracks)>1:out+='<figcaption>'+esc(pilot_text(track['label'],pl))+'</figcaption>'
            out+='<div class="interval-axis-labels"><div><span>'+esc(fmt(lo))+'</span><span>'+esc(fmt(hi))+'</span></div></div>'
            for i in distinct_indices(tracks):
                st=track['steps'][i]
                lbl=step_name(st,i,len(track['steps']))+((' · '+st['date'][8:10]+'.'+st['date'][5:7]) if st.get('date') else '')
                out+='<div class="interval-figure-row"><span>'+esc(lbl)+'</span>'+interval_mark(st['value'],(lo,hi),st['kind'])+'<strong>'+esc(pair(st['value']))+'</strong></div>'
            out+='</figure>'
        return out+'</div>'
    def formulas():
        fs=p.get('formulas',[])
        if not fs:return ''
        out='<div class="research-formulas"><h3>'+esc(tr('Общая формула','General formula'))+'</h3>'
        for f in fs:
            out+='<div class="research-formula"><span>'+esc(pilot_text(f['label'],pl))+'</span><div>'+(math_render(f['tex']) if math_render else esc(f['tex']))+'</div></div>'
        return out+'</div>'
    def publication():
        note=n.get('publication_next')
        if not note:return ''
        return '<h3>'+esc(tr('Следующая публикация','Next publication'))+'</h3>'+para(note)
    def method(full=False):
        steps=n.get('method_steps',[])
        if steps:
            names=n.get('method_titles',[])
            if full:
                return '<h3>'+esc(tr('Ход математической работы','Mathematical approach'))+'</h3>'+''.join(('<h4 class="research-method-heading">'+esc(names[i])+'</h4>' if i<len(names) else '')+para(x) for i,x in enumerate(steps))
            flow='<ol class="research-method-flow">'+''.join('<li>'+esc(x)+'</li>' for x in names)+'</ol>' if names else ''
            return '<h3>'+esc(tr('Идея доказательства','Proof idea'))+'</h3>'+flow+'<p class="resource-links"><a href="#verification">'+esc(tr('Ход доказательства','Proof approach'))+'</a></p>'
        return '<h3>'+esc(tr('Метод исследования','Research method'))+'</h3>'+para(n['method']) if n.get('method') else ''
    complete=e.get('portfolio',{}).get('status')=='complete'
    state=reader_status(e,pl) if 'portfolio' in e else research_stage(e,pl)
    short=preparation_label(e,pl)
    nav=[('abstract',tr('Задача','Problem')),('results',tr('Результаты','Results')),('verification',tr('Доказательство','Proof') if complete else tr('Метод','Method')),('history',tr('История','History')),('materials',tr('Источники','Sources'))]
    out='<div class="breadcrumb">'+back+'</div><article class="manuscript pilot-reader theorem-reader" lang="'+pl+'"><header class="paper-header"><p class="discipline">'+esc(domain_name(domain(e),pl))+'</p><h1>'+esc(t['title'])+'</h1><div class="paper-byline theorem-byline"><strong>'+esc(state)+'</strong></div>'
    out+='</header><div id="reading-nav-start" aria-hidden="true"></div><nav class="article-nav research-article-nav" aria-label="'+esc(tr('Разделы','Sections'))+'">'+''.join('<a href="#'+k+'">'+esc(v)+'</a>' for k,v in nav)+'<a href="#all" class="all-sections" data-full-label="'+esc(tr('Читать целиком','Read in full'))+'" data-compact-label="'+esc(tr('По разделам','By section'))+'">'+esc(tr('Читать целиком','Read in full'))+'</a></nav><div class="paper-layout" id="all"><div class="paper-text">'
    result=result_date_line(e,pl,date_display)+'<p class="research-big-bound">'+esc(headline_data(e)['value'][pl])+'</p>'+scientific_metric(e,pl)+result_explanation(e,pl)+prior_context(e,pl,related)+formulas()+table()
    if not complete and not e.get('reader_brief'):result+='<h3>'+tr('Открытая часть','Open part')+'</h3>'+para(n.get('bottleneck',t['remaining']))
    result+=note_paragraph(e,pl,date_display)+next_explanation(e,pl)+portfolio_subresults(e,pl,date_display)
    copy='<div class="research-copy"><button type="button" class="copy-research" data-copied="'+esc(tr('Скопировано','Copied'))+'" data-fail="'+esc(tr('Не удалось скопировать','Copy failed'))+'">'+esc(tr('Копировать таблицу','Copy table'))+'</button><span class="copy-status" aria-live="polite"></span></div>'
    if p.get('trajectory'):result+='<details class="research-exact-disclosure"><summary>'+tr('Точные дроби','Exact fractions')+'</summary>'+table(True)+copy+'</details>'
    out+=section('abstract',tr('Задача','Problem'),article_intro(e,pl,date_display,related))
    out+=section('results',tr('Результаты','Results'),result)
    proof=proof_explanation(e,pl,True) if e.get('proof_outline') else method(True)+para(n['verification'])

    out+=section('verification',tr('Доказательство','Proof') if complete else tr('Метод исследования','Method'),proof)
    out+=section('history',tr('История исследования','Research history'),scientific_history(rows,pl,date_display))
    materials=para(n['prior'])+sources() if not e.get('editorial') else ''
    if e['visibility']=='published':
        used={c['url'] for c in e.get('editorial',{}).get('citations',[])}
        if e.get('proof_outline'):used.add(e['evidence'][e['proof_outline']['ref']]['url'])
        if e.get('note'):used.add(e['evidence'][e['note']['ref']]['url'])
        materials+=''.join('<p>'+evidence_link(i)+'</p>' for i,s in enumerate(e['evidence']) if s['url'] not in used)
    out+=section('materials',tr('Источники','Sources'),materials)
    out+='</div><aside class="paper-aside">'
    if short and e.get('publication_result'):out+='<div class="aside-block"><h2>'+tr('Подготовка публикации','Publication preparation')+'</h2><p>'+esc(short)+'</p></div>'

    if siblings:out+='<div class="aside-block research-other"><h2>'+tr('Связанные исследования','Related research')+'</h2>'+siblings+'</div>'
    return research_nav(out+'</aside></div></article>',available)
