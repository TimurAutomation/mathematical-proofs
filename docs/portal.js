document.addEventListener("click",async(e)=>{
  const a=e.target.closest("a[data-language]");
  if(a&&!e.ctrlKey&&!e.metaKey&&!e.shiftKey&&!e.altKey){
    const u=new URL(a.href,location.href);
    if(u.pathname===location.pathname&&u.origin===location.origin){
      e.preventDefault();document.querySelector(".other-langs")?.removeAttribute("open");return;
    }
    // Never navigate to a translated fragment natively: browser fragment
    // scrolling and our reader restoration were previously competing.
    u.hash="";
    // Locale links are reused by the browser; never carry a stale anchor or position.
    for(const k of ["reader","position","relative","readfrom","closed","researchAt","researchOffset","researchSection","localeY","returnY","catalogue"])u.searchParams.delete(k);
    const h=readerHash().slice(1);
    const y=Math.max(0,Math.round(window.scrollY||0));
    if(articleSections.length){
      u.searchParams.set("reader",validSection.test(h)?h:defaultReaderSection);
      const navY=navStart?navStart.getBoundingClientRect().top+window.scrollY:0;
      const below=window.scrollY>=navY&&navY>0;
      u.searchParams.set("position",String(Math.round(below?window.scrollY-navY:window.scrollY)));
      if(below)u.searchParams.set("relative","nav");
      if(h==="all")u.searchParams.set("readfrom",returnSection.slice(1));
      if(allCollapsed)u.searchParams.set("closed","1");
    }else if(document.querySelector('.research-reader')){
      u.searchParams.set("localeY",String(y));
    }else{
      const view=document.querySelector('[data-catalogue-view]:not([hidden])');
      if(view){u.searchParams.set("catalogue",view.dataset.catalogueView);u.searchParams.set("localeY",String(y))}
    }
    if(params.has("returnY")&&document.querySelector('[data-research-return]'))u.searchParams.set("returnY",params.get("returnY"));
    a.href=u.href;
  }
  const copy=e.target.closest(".copy-research");
  if(copy){
    const table=copy.closest("section")?.querySelector(".research-exact table");
    if(!table)return;
    const value=[...table.rows].map(row=>[...row.cells].map(cell=>cell.innerText.replace(/\s+/g," ").trim()).join("\t")).join("\n");
    const status=copy.parentElement.querySelector(".copy-status");
    try{await writePortalClipboard(value);status.textContent=copy.dataset.copied}catch{status.textContent=copy.dataset.fail}
    return;
  }
  const button=e.target.closest(".copy-bib");if(!button)return;
  const value=document.querySelector("#bibtex").textContent;
  const status=button.closest(".citation-box").querySelector(".copy-status");
  try{
    await writePortalClipboard(value)
    status.textContent=button.dataset.copied;
  }catch{const range=document.createRange();range.selectNodeContents(document.querySelector("#bibtex"));const sel=window.getSelection();sel.removeAllRanges();sel.addRange(range);status.textContent=button.dataset.fail}
});
async function writePortalClipboard(value){
 if(navigator.clipboard&&window.isSecureContext){try{await navigator.clipboard.writeText(value);return}catch{}}
 const t=document.createElement("textarea");t.value=value;t.style.position="fixed";t.style.top="0";t.style.left="0";t.style.opacity="0";document.body.append(t);
 const active=document.activeElement;const y=window.scrollY||0;
 try{t.focus({preventScroll:true});t.select();if(!document.execCommand("copy"))throw Error("copy")}finally{t.remove();active?.focus({preventScroll:true});if(window.scrollY!==y)window.scrollTo({top:y,behavior:"instant"})}
}
const validSection=/^(?:abstract|results|result-\d+|subresult-[a-z0-9][a-z0-9-]{0,100}|verification|materials|citation|history|rights|all)$/;
function readerHash(){
 const h=location.hash;
 if(h)return h;
 const q=new URLSearchParams(location.search).get("reader");
 return validSection.test(q||"")?"#"+q:"";
}

const params=new URLSearchParams(location.search);
const incomingReader=params.get("reader");
const incomingPosition=params.get("position");
const incomingRelative=params.get("relative");
const initialFragment=typeof window.__portalInitialFragment==="string"?window.__portalInitialFragment:"";
let initialAt=params.get("at");
let renderedHash=null;
const allowedLangs=["en","ru","es","ja","zh-Hans","zh-Hant"];
const requested=params.get("lang");
const selected=allowedLangs.includes(requested)?requested:document.documentElement.lang;
const back=document.querySelector("[data-portal-back]");
if(back){
  const paths=JSON.parse(back.dataset.portalBack);
  const target=paths[selected]||paths.en;
  const from=validSection.test(params.get("from")||"")?params.get("from"):"verification";
  const u=new URL(target.href,location.href);
  if(params.get("mode")==="full"){u.hash="all";u.searchParams.set("readfrom",validSection.test(params.get("readfrom")||"")&&params.get("readfrom")!=="all"?params.get("readfrom"):from);u.searchParams.set("at",from)}
  else u.hash=from;
  back.href=u.href;back.textContent=target.label;back.lang=selected;
}
document.addEventListener("click",e=>{
  const a=e.target.closest("a[href]");if(!a)return;
  const raw=a.getAttribute("href");if(raw.startsWith("#"))return;
  const u=new URL(a.href,location.href);
  if(u.protocol!==location.protocol||u.host!==location.host||!u.pathname.includes("/evidence/")||!u.pathname.endsWith(".html"))return;
  let from=params.get("from");
  if(!validSection.test(from||"")){
    const section=a.closest(".paper-text section");
    from=section?.id||"verification";
    if(from==="results"){
      const preceding=[...section.querySelectorAll("[id^='result-']")].filter(x=>x.compareDocumentPosition(a)&Node.DOCUMENT_POSITION_FOLLOWING);
      if(preceding.length)from=preceding.at(-1).id;
    }
  }
  u.searchParams.set("lang",selected);u.searchParams.set("from",from);
  if(readerHash()==="#all"||params.get("mode")==="full"){
    u.searchParams.set("mode","full");u.searchParams.set("readfrom",readerHash()==="#all"?returnSection.slice(1):params.get("readfrom")||from)
  }
  a.href=u.href;
});
function lineRange(){
 const m=location.hash.match(/^#L(\d+)(?:-L(\d+))?$/);if(!m)return;
 document.querySelectorAll(".code-line.highlight").forEach(x=>x.classList.remove("highlight"));
 const a=Number(m[1]),b=Number(m[2]||m[1]);for(let i=a;i<=Math.min(b,a+500);i++)document.getElementById("L"+i)?.classList.add("highlight");
 document.getElementById("L"+a)?.scrollIntoView({block:"center"});
}
window.addEventListener("hashchange",lineRange);
if(/^#L\d+(?:-L\d+)?$/.test(initialFragment)){
 try{const u=new URL(location.href);u.hash=initialFragment;history.replaceState(history.state,"",u)}catch{}
}
lineRange();

/* Progressive enhancement: real section anchors and native details are usable
   without scripting. With JS, keep one reading section in view. */
// Reader presentation: retain original source links, exact metadata and anchor identities.
function presentScientificArticle(){
 const article=document.querySelector("article.manuscript:not(.theorem-reader)");
 if(!article)return;
 article.classList.add("reader-article-v2");
 const lang=document.documentElement.lang||"en";
 const labels={
 en:["Article information","Version","Author","Publication","Copy citation","References","Sources","Manuscript source","Proof materials","Article sources","Research topics","Preprint","PDF","Read all","Sections"],
 ru:["Об статье","Версия","Автор","Публикация","Скопировать цитату","Литература","Источники","Исходник статьи","Доказательные материалы","Исходники статьи","Научные темы","Препринт","PDF","Читать всё","Разделы"],
 es:["Información del artículo","Versión","Autor","Publicación","Copiar cita","Referencias","Fuentes","Texto fuente","Materiales de prueba","Fuentes del artículo","Temas","Prepublicación","PDF","Leer todo","Secciones"],
 ja:["論文情報","版","著者","公開","引用をコピー","参考文献","ソース","原稿ソース","証明資料","論文ソース","研究テーマ","プレプリント","PDF","全文","セクション"],
 "zh-Hans":["文章信息","版本","作者","发表","复制引用","参考文献","来源","原稿源文件","证明材料","文章源文件","研究主题","预印本","PDF","阅读全文","章节"],
 "zh-Hant":["文章資訊","版本","作者","發表","複製引用","參考文獻","來源","原稿原始檔","證明材料","文章原始檔","研究主題","預印本","PDF","閱讀全文","章節"]};
 const l=labels[lang]||labels.en;
 const make=(tag,cls,text)=>{const e=document.createElement(tag);if(cls)e.className=cls;if(text)e.textContent=text;return e};
 const nav=article.querySelector(".article-nav"),aside=article.querySelector(".paper-aside"),citation=article.querySelector("#citation"),materials=article.querySelector("#materials");
 const originalAsideLinks=[...aside?.querySelectorAll(".file-list a")||[]];
 const originalAsidePdf=[...aside?.querySelectorAll(".file-list li")||[]];
 const localNotes=[...document.querySelectorAll('main>.source-note[role="note"],.paper-header>.source-note[role="status"]')].filter(n=>/Local review|Local preview/i.test(n.textContent));
 const citationText=citation?.querySelector(":scope > p")?.textContent?.trim()||"";
 const bibText=citation?.querySelector("#bibtex")?.textContent?.trim()||"";
 const citationDoi=[...citation?.querySelectorAll(":scope > p a[href^='https://doi.org/']")||[]].map(a=>a.href)[0]||bibText.match(/https:\/\/doi\.org\/[^}\s]+/)?.[0];
 const ref=citation?.querySelector(".scholarly-references");
 const citeVersion=citation?.querySelector(":scope > p")?.textContent?.match(/\.\s+(v?\d+(?:\.\d+)*)(?:\s+\(\d{4}\))?\.\s*$/i)?.[1];
 // Existing citation URL remains a valid reference anchor; bibliography is the visible section.
 if(ref){
  const h=citation.querySelector("h2");if(h)h.textContent=l[5];
  const title=ref.previousElementSibling, note=title?.classList.contains("source-note")?title:null;
  const repeated=note?.previousElementSibling||title;
  if(repeated?.tagName==="H3")repeated.remove();
  for(const node of [...citation.children])if(node!==h&&node!==ref&&node!==note)node.remove();
  for(const li of ref.querySelectorAll("li"))for(const n of li.childNodes)if(n.nodeType===3)n.nodeValue=n.nodeValue.replace(/([.,;]\s+|\(online\s+)\d{1,2}\s+(?:January|February|March|April|May|June|July|August|September|October|November|December)\s+(\d{4})(?=[.,;\s]|$)/g,"$1$2");
  const a=nav?.querySelector('a[href="#citation"]');if(a)a.textContent=l[5];
 }
 // Copy a human-readable citation; machine BibTeX/CFF remain available through their actual URLs.
 if(aside){
  const header=article.querySelector(".paper-header"),author=header?.querySelector('.paper-byline a'),date=header?.querySelector('.paper-byline time'),pdfs=[...header?.querySelectorAll('a.primary-pdf')||[]];
  const history=article.querySelector("#history"),versions=[...history?.querySelectorAll(".version-list>details")||[]];
  const current=versions.find(x=>x.open)||versions[0];
  const version=current?.querySelector("summary strong")?.textContent?.split("·").pop().trim();
  const localDraft=localNotes.some(n=>/unpublished|not published|not registered/i.test(n.textContent))||Boolean(history?.textContent?.match(/candidate is private|release and DOI are not published/i));
  const ui={
   en:["Publication details","Citation","First published","Current manuscript","Research field","Pages","Version history","Sources","Reserved DOI","Copy citation","Copied","Select and copy the citation.","GitHub","Zenodo"],
   ru:["Об статье","Цитирование","Первая публикация","Текущая рукопись","Область исследования","Страницы","История версий","Материалы","Зарезервированный DOI","Копировать цитату","Скопировано","Выделите и скопируйте цитату.","GitHub","Zenodo"],
   es:["Detalles del artículo","Cita","Primera publicación","Manuscrito actual","Área de investigación","Páginas","Historial de versiones","Materiales","DOI reservado","Copiar cita","Copiado","Seleccione y copie la cita.","GitHub","Zenodo"],
   ja:["論文情報","引用","初版公開","現在の原稿","研究分野","ページ","版の履歴","資料","予約済み DOI","引用をコピー","コピーしました","引用を選択してコピーしてください。","GitHub","Zenodo"],
   "zh-Hans":["文章信息","引用","首次发表","当前稿件","研究领域","页数","版本历史","资料","预留 DOI","复制引用","已复制","请选择并复制引用。","GitHub","Zenodo"],
   "zh-Hant":["文章資訊","引用","首次發表","目前稿件","研究領域","頁數","版本歷史","資料","預留 DOI","複製引用","已複製","請選取並複製引用。","GitHub","Zenodo"]
  };const u=ui[lang]||ui.en;
  const card=make("div","aside-block article-facts");card.append(make("h2","",u[0]));const dl=make("dl","article-fact-list");
  function fact(name,value){if(!value)return;const dt=make("dt","",name),dd=make("dd","");if(typeof value==="string")dd.textContent=value;else dd.append(value);dl.append(dt,dd)}
  const draftVersion=history?.textContent?.match(/current\s+([0-9.]+)\s+candidate/i)?.[1];
  fact(l[1],draftVersion||citeVersion||(!localDraft?version:null));
  fact(l[2],author?.cloneNode(true));
  fact(localDraft?l[3]:u[2],date?.cloneNode(true));
  fact(u[4],header?.querySelector(".discipline")?.textContent);
  const primary=originalAsidePdf.find(li=>li.querySelector("a.pdf-link"));const pages=primary?.querySelector("small")?.textContent?.split("·")[0].trim();
  if(pages)fact(u[5],pages);
  const topic=article.querySelector(".catalogue-topics summary")?.textContent?.match(/\d+/)?.[0];if(topic)fact(l[10],topic);
  const doi=header?.querySelector('a[href^="https://doi.org/"]')?.href||citationDoi;
  if(doi){const a=make("a","",doi.replace("https://doi.org/",""));a.href=doi;fact(localDraft?u[8]:"DOI",a)}
  card.append(dl);
  const actions=make("div","article-fact-actions");
  for(const a of header?.querySelectorAll(".paper-actions a")||[]){const x=a.cloneNode(true);x.className="article-fact-link";actions.append(x)}
  
  const sourceLink=make("a","article-fact-link",u[7]);sourceLink.href="#materials";actions.append(sourceLink);card.append(actions);
  const citeBlock=make("div","aside-block article-citation");citeBlock.append(make("h2","",u[1]));
  const cite=citationText||[author?.textContent,header?.querySelector("h1")?.textContent,date?.dateTime?.slice(0,4)].filter(Boolean).join(". ");
  const citeFull=cite+(doi&&!cite.includes(doi)&&!localDraft?" "+doi:"");
  citeBlock.append(make("p","article-citation-text",citeFull));
  const b=make("button","article-cite-copy",u[9]);b.type="button";const status=make("span","sr-only");status.setAttribute("role","status");
  b.addEventListener("click",async()=>{try{await navigator.clipboard.writeText(citeFull);status.textContent=u[10];b.textContent=u[10];setTimeout(()=>b.textContent=u[9],1600)}catch{status.className="citation-fallback";status.textContent=u[11];const range=document.createRange();range.selectNodeContents(citeBlock.querySelector(".article-citation-text"));const sel=window.getSelection();sel.removeAllRanges();sel.addRange(range)}});
  citeBlock.append(b,status);aside.replaceChildren(card,citeBlock);aside.setAttribute("aria-label",u[0]);
 }
 if(materials){
  const list=materials.querySelector(".material-list"),pdf=materials.querySelector(".file-list");
  const sources=make("div","reader-source-links"),seen=new Set();
  const manuscriptLinks=[...materials.querySelectorAll(".machine-files a")];
  const inlineLinks=[...materials.querySelectorAll(":scope > a")];
  const links=[...manuscriptLinks,...materials.querySelectorAll(".material-list a"),...inlineLinks,...originalAsideLinks];
  const directManuscripts=new Set(manuscriptLinks.map(a=>decodeURIComponent(new URL(a.href,location.href).pathname.split("/").pop()||"")).filter(n=>/\.tex$/i.test(n)));
  const rows=make("ul","reader-file-grid");
  const push=(a,label,sub)=>{const key=a.href;if(seen.has(key))return;seen.add(key);const li=make("li","reader-file");const link=a.cloneNode(true);link.textContent=label;li.append(link);if(sub)li.append(make("small","",sub));rows.append(li)};
  const pdfRows=pdf?[...pdf.querySelectorAll("li")]:originalAsidePdf;
  for(const li of pdfRows){const a=li.querySelector("a.pdf-link");if(a)push(a,a.textContent,li.querySelector("small")?.textContent?.split("·")[0].trim())}
  if(!pdfRows.some(li=>li.querySelector("a.pdf-link")))for(const a of article.querySelectorAll(".paper-header .primary-pdf"))push(a,a.textContent,"");
  for(const a of links){
   const url=new URL(a.href,location.href),name=decodeURIComponent(url.pathname.split("/").pop()||"");
   if(/\.zip$/i.test(name)){const proof=/proof|certificate|supplement/i.test(name);const size=a.closest("li")?.querySelector("small")?.textContent?.split("·")[0].trim();const kb=Number(size?.match(/^([0-9]+) KB$/)?.[1]);const display=kb>=1024?Math.round(kb/1024*10)/10+" MB":size;push(a,proof?l[8]:l[9],name+(display?" · "+display:""))}
   else if(/\.(tex|lean|py|rs)$/i.test(name)){if(/\/releases\/download\//.test(url.pathname)&&directManuscripts.has(name)&&!manuscriptLinks.includes(a))continue;push(a,l[7],name)}
   else if(/^(?:SOURCE-NOTICE|REPRODUCE|REPRODUCIBILITY|THIRD-PARTY-NOTICES)\.md$/i.test(name)){push(a,l[6],name)}
  }
  if(rows.children.length){
   sources.append(rows);const title=list?.previousElementSibling;if(title?.tagName==="H3")title.remove();
   if(pdf)pdf.replaceWith(sources);else if(list)list.before(sources);else materials.append(sources);
   list?.remove();materials.querySelector(".machine-files")?.remove();
   for(const a of inlineLinks)if(seen.has(a.href))a.remove();
   for(const n of [...materials.childNodes])if(n.nodeType===3&&/^\s*·\s*$/.test(n.nodeValue))n.remove();
   for(const n of materials.querySelectorAll(":scope > p"))if(/available in the sidebar\.$/i.test(n.textContent))n.remove();
  }
  // Other formats remain in the release/source repository, not a long reader-facing inventory.
  for(const small of materials.querySelectorAll("small"))if(/SHA-256/.test(small.textContent))small.textContent=small.textContent.split("·")[0].trim();
 }
 // Keep the preview status machine-readable and the explicit history status; no intrusive top banner.
 for(const banner of localNotes)banner.hidden=true;
 if(nav){
  const toggle=nav.querySelector(".all-sections");
  if(toggle){nav.prepend(toggle);toggle.dataset.fullLabel=l[13];toggle.dataset.compactLabel=l[14]}
 }
}
presentScientificArticle();
// The current article is the reader; historical releases stay in the repository.
for(const article of document.querySelectorAll("article.manuscript:not(.theorem-reader)")){
 article.querySelector("#history")?.remove();
 for(const a of article.querySelectorAll('a[href="#history"]'))a.remove();
 for(const d of article.querySelectorAll(".result-entry"))d.open=false;
}
// Keep comparison with independent prior literature, not a changelog of our releases.
for(const table of document.querySelectorAll(".manuscript:not(.theorem-reader) .result-body table,.topic-article table")){
 const rows=[...table.querySelectorAll("tr")],header=[...rows[0]?.querySelectorAll("th")||[]].map(x=>x.textContent.trim());
 if(header.join("|")!=="Stage|Lower bound|Upper bound")continue;
 const old=rows.slice(1).filter(r=>/^V\d+(?:\.\d+)*(?:\s+and\s+V\d+(?:\.\d+)*)?$/i.test(r.cells[0]?.textContent.trim()||""));
 if(!old.length||old.at(-1)!==rows.at(-1))continue;
 // Existing source tables end with the actual current result. The pinned scientific source retains every historical comparison.
 for(const row of old.slice(0,-1))row.remove();
 old.at(-1).cells[0].textContent="This article";
 rows[0].cells[0].textContent="Work";
}
for(const aside of document.querySelectorAll(".topic-aside .aside-block")){
 if(aside.querySelector('a[href$="#history"]'))aside.remove();
}


const articleSections=[...document.querySelectorAll(".paper-text>section[id]")];
const isResearchReader=Boolean(document.querySelector(".theorem-reader"));
const defaultReaderSection="all";
const navLinks=[...document.querySelectorAll(".article-nav a[href^='#']")];
if(articleSections.length){
 document.documentElement.classList.add("reader-enhanced");
 try{history.scrollRestoration="manual"}catch{}
}
const articleNav=document.querySelector(".article-nav");
const navStart=document.getElementById("reading-nav-start");
const modeNote=document.querySelector(".reading-mode-note");
let fullSnapshot=null;
const storedReturn=history.state?.portalReturn||params.get("readfrom")||"";
let returnSection=validSection.test(storedReturn)&&storedReturn!=="all"?"#"+storedReturn:isResearchReader?"#results":"#abstract";
let allCollapsed=!isResearchReader||history.state?.portalClosed===true||params.get("closed")==="1";
function saveReaderState(hash=readerHash(),keepQuery=false){
 try{const u=new URL(location.href);u.hash=keepQuery?"":hash;
  u.searchParams.delete("at");u.searchParams.delete("readfrom");u.searchParams.delete("closed");
  u.searchParams.delete("reader");u.searchParams.delete("position");u.searchParams.delete("relative");
  if(keepQuery)u.searchParams.set("reader",hash.slice(1)||defaultReaderSection);
  if(hash==="#all")u.searchParams.set("readfrom",returnSection.slice(1));
  if(allCollapsed)u.searchParams.set("closed","1");
  history.replaceState({...history.state,portalReturn:returnSection.slice(1),portalClosed:allCollapsed},"",u);renderedHash=hash
 }catch{}
}
const readToggle=document.querySelector(".all-sections");
function readingView(scroll=false,override=null,keepQuery=false){
 if(!articleSections.length)return;
 let hash;try{hash=decodeURIComponent((override===null?readerHash():override).slice(1))}catch{hash=""}
 const target=hash?document.getElementById(hash):null;
 if(!hash||(!target&&hash!=="all"))hash="all";
 const full=hash==="all";
 if(!full)returnSection=validSection.test(hash)?"#"+hash:"#"+defaultReaderSection;
 if(readToggle){readToggle.textContent=full?readToggle.dataset.compactLabel:readToggle.dataset.fullLabel;readToggle.href=full?returnSection:"#all";readToggle.classList.toggle("is-full",full)}
 document.documentElement.classList.toggle("reader-full",full);
 if(modeNote)modeNote.textContent=full?modeNote.dataset.fullHelp:modeNote.dataset.compactHelp;
 const section=target?.closest(".paper-text>section")||articleSections[0];
 for(const item of articleSections)item.hidden=full?isResearchReader&&["history","materials"].includes(item.id):item!==section;
 if(isResearchReader&&full&&!fullSnapshot){fullSnapshot=[...document.querySelectorAll(".result-entry")].map(d=>[d,allCollapsed?false:d.open]);for(const [d] of fullSnapshot)d.open=true}
 if(isResearchReader&&!full&&fullSnapshot){for(const [d,open] of fullSnapshot)d.open=open;fullSnapshot=null}
 for(const a of navLinks){
  if(!a.classList.contains("all-sections")&&!full&&a.hash==="#"+(section.id==="rights"?"materials":section.id))a.setAttribute("aria-current","location");
  else if(a.classList.contains("all-sections")&&full)a.setAttribute("aria-current","location");
  else a.removeAttribute("aria-current");
 }
 const disclosure=target?.closest(".result-entry, .theorem-reader details[id^='subresult-']");
 if(isResearchReader&&!full&&allCollapsed)for(const d of document.querySelectorAll(".result-entry"))d.open=false;
 if(disclosure){disclosure.open=true;allCollapsed=false}
 const at=full&&validSection.test(initialAt||"")?document.getElementById(initialAt):null;initialAt=null;
 const scrollTarget=at||target;
 saveReaderState(hash?"#"+hash:"",keepQuery);
 if(scroll&&scrollTarget)requestAnimationFrame(()=>scrollTarget.scrollIntoView({block:"start",behavior:"instant"}));
}
document.addEventListener("click",e=>{
 const skip=e.target.closest(".skip");
 if(skip&&articleSections.length){e.preventDefault();const visible=articleSections.find(s=>!s.hidden);const target=visible||document.getElementById("content");target.tabIndex=-1;target.focus({preventScroll:true});target.scrollIntoView({block:"start"});return}
 const summary=e.target.closest(".result-entry>summary");
 if(summary&&articleSections.length){
  // Native details toggling can shift a sticky layout and its scroll anchor.
  // Change state synchronously, then keep the clicked summary at its viewport position.
  e.preventDefault();const d=summary.parentElement;const top=summary.getBoundingClientRect().top;
  d.open=!d.open;
  if(readerHash()!=="#all"){const hash=d.open?"#"+d.id:readerHash()==="#"+d.id?"#results":readerHash();allCollapsed=!document.querySelector(".result-entry[open]");if(hash!==readerHash())returnSection=hash;saveReaderState(hash)}
  const delta=summary.getBoundingClientRect().top-top;if(Math.abs(delta)>1)window.scrollBy({top:delta,behavior:"instant"});
  return;
 }
 const button=e.target.closest("[data-results]");
 if(button){const open=button.dataset.results==="open";for(const d of document.querySelectorAll(".result-entry"))d.open=open;
  if(readerHash()!=="#all"){allCollapsed=!open;if(!open){returnSection="#results";saveReaderState("#results")}else saveReaderState()}return}
 const a=e.target.closest("a[href^='#']");
 if(a&&articleSections.length&&!e.ctrlKey&&!e.metaKey&&!e.shiftKey&&!e.altKey&&validSection.test(a.hash.slice(1))){
  e.preventDefault();
  const destination=a.hash,oldY=window.scrollY;
  const navTop=(navStart||articleNav).getBoundingClientRect().top+oldY;
  // A sticky section switch should keep its tab bar in place. If the
  // reader was scrolled deep into an old section, the new section starts
  // at the bar, not at a stale offset in a shorter document.
  const y=Math.min(oldY,Math.max(0,navTop));
  if(destination!==readerHash()){
   try{history.replaceState({...history.state,portalY:oldY},"",location.href)}catch{}
   const u=new URL(location.href);u.hash=destination;
   history.pushState({...history.state,portalY:y},"",u);
  }
  readingView(false);
  const result=/^#(?:result-\d+|subresult-[a-z0-9-]+)$/.test(destination)?document.getElementById(destination.slice(1)):null;
  if(result)result.scrollIntoView({block:"start",behavior:"instant"});
  else if(Math.abs(window.scrollY-y)>1)window.scrollTo({top:y,behavior:"instant"});
  return;
 }
});
function restoreReaderPosition(y){
 if(Number.isFinite(y)&&Math.abs(window.scrollY-y)>1)window.scrollTo({top:Math.max(0,y),behavior:"instant"});
}
window.addEventListener("popstate",()=>{
 if(!articleSections.length)return;
 if(history.state?.portalReturn&&validSection.test(history.state.portalReturn))returnSection="#"+history.state.portalReturn;
 allCollapsed=history.state?.portalClosed===true;
 readingView(false);
 if(Number.isFinite(history.state?.portalY))restoreReaderPosition(history.state.portalY);
 else if(readerHash()&&readerHash()!=="#all")document.getElementById(readerHash().slice(1))?.scrollIntoView({block:"start",behavior:"instant"});
});
window.addEventListener("hashchange",()=>{
 if(!articleSections.length||readerHash()===renderedHash)return;
 readingView(true);
});
if(!articleSections.length&&initialFragment&&!/^#L\d+/.test(initialFragment)){
 const target=document.getElementById(initialFragment.slice(1));
 try{const u=new URL(location.href);u.hash=initialFragment;history.replaceState(history.state,"",u)}catch{}
 target?.scrollIntoView({block:"start",behavior:"instant"});
}
const navigationType=typeof performance!=="undefined"?performance.getEntriesByType("navigation")[0]?.type:"navigate";
const readerScrollKey=()=>location.pathname+"::reader:"+(readerHash()||"#"+defaultReaderSection);
function readScroll(key){try{const value=sessionStorage.getItem(key);return value===null?null:Number(value)}catch{return null}}
function rememberReader(){
 const y=window.scrollY||0;
 try{sessionStorage.setItem(readerScrollKey(),String(y))}catch{}
}
if(articleSections.length){
 const incoming=validSection.test(incomingReader||"")?incomingReader:null;
 const initial=incoming?"#"+incoming:initialFragment||location.hash;
 const restored=navigationType==="reload"||navigationType==="back_forward";
 if(incoming&&incomingPosition!==null&&Number.isFinite(Number(incomingPosition))){
  // No hash in the URL while the translated document is still loading.
  readingView(false,initial,true);
  const base=incomingRelative==="nav"&&navStart?navStart.getBoundingClientRect().top+window.scrollY:0;
  restoreReaderPosition(base+Math.max(0,Number(incomingPosition)));
 }else if(restored){
  const key=location.pathname+"::reader:"+(initial||"#"+defaultReaderSection);
  const saved=readScroll(key);
  const y=Number.isFinite(saved)?saved:Number.isFinite(history.state?.portalY)?history.state.portalY:0;
  readingView(false,initial,Boolean(initial));restoreReaderPosition(y);
 }else if(initial){
  // Explicit deep links still work, through the same controlled view.
  readingView(!incoming,initial,true);
 }else readingView(false);
 window.addEventListener("scroll",rememberReader,{passive:true});
 window.addEventListener("pagehide",rememberReader);
 window.addEventListener("beforeunload",rememberReader);
}

let printing=null;
window.addEventListener("beforeprint",()=>{
 if(!articleSections.length)return;
 printing=[...document.querySelectorAll(".result-entry")].map(d=>[d,d.open]);
 for(const [d] of printing)d.open=true;
 for(const s of articleSections)s.hidden=false;
});
window.addEventListener("afterprint",()=>{
 if(printing){for(const [d,open] of printing)d.open=open;printing=null}
 readingView();
});
/* User-selected color mode; no external dependencies or network. */
const themeButton=document.querySelector(".theme-toggle");
function syncTheme(){
 const dark=document.documentElement.dataset.theme==="dark";
 if(themeButton)themeButton.setAttribute("aria-pressed",String(dark));
}
themeButton?.addEventListener("click",()=>{
 const dark=document.documentElement.dataset.theme!=="dark";
 document.documentElement.dataset.theme=dark?"dark":"light";
 try{localStorage.setItem("academic-theme",dark?"dark":"light")}catch{}
 if(location.protocol==="file:"||new URLSearchParams(location.search).has("theme")){
  const u=new URL(location.href);u.searchParams.set("theme",dark?"dark":"light");try{history.replaceState(history.state,"",u)}catch{}
 }
 syncTheme();
});
document.addEventListener("click",e=>{
 if(location.protocol!=="file:")return;
 const a=e.target.closest("a[href]");if(!a||a.getAttribute("href").startsWith("#"))return;
 const u=new URL(a.href,location.href);
 if(u.protocol==="file:"&&u.pathname.endsWith(".html")){
  u.searchParams.set("theme",document.documentElement.dataset.theme==="dark"?"dark":"light");a.href=u.href;
 }
});
syncTheme();

/* Catalogue: one public work registry, two reader views. */
const searchBox=document.querySelector(".catalogue-search");
if(searchBox){
 const input=searchBox.querySelector("input"),empty=searchBox.querySelector("#research-empty");
 const cards=[...document.querySelectorAll(".paper-list>li")],topics=[...document.querySelectorAll(".topic-catalogue-row")];
 const tabs=document.querySelector(".catalogue-views"),views=[...document.querySelectorAll("[data-catalogue-view]")],modes=[...tabs.querySelectorAll("[data-catalogue-mode]")];
 const groups=[...document.querySelectorAll(".topic-catalogue-group")],notes=[...document.querySelectorAll(".research-note")];
 const normal=s=>s.normalize("NFKC").toLocaleLowerCase().trim();
 const researchFilters=document.querySelector(".research-filters");
 const field=researchFilters?.querySelector('[data-research-filter="domain"]'),status=researchFilters?.querySelector('[data-research-filter="status"]'),count=researchFilters?.querySelector(".research-filter-count");
 const originalPlaceholder=input.placeholder;
 const filterKey="portal:research-filter:"+document.documentElement.lang;
 function rememberFilters(){
  if(active!=="research"||!researchFilters)return;
  try{sessionStorage.setItem(filterKey,JSON.stringify({q:input.value,field:field.value,status:status.value}))}catch{}
 }
 if(researchFilters){
  researchFilters.hidden=false;
  try{const saved=JSON.parse(sessionStorage.getItem(filterKey)||"null");if(saved&&(params.has("returnY")||["reload","back_forward"].includes(performance.getEntriesByType("navigation")[0]?.type))){input.value=saved.q||"";field.value=saved.field||"";status.value=saved.status||""}}catch{}
 }
 let preSearch=null;
 let active="works";
 function filter(){
  const q=normal(input.value);let matches=0,topicMatches=0,noteMatches=0;
  if(q&&!preSearch)preSearch=new Map(cards.map(c=>[c,c.querySelector(".catalogue-topics")?.open]));
  for(const card of cards){
   const details=card.querySelector(".catalogue-topics"),links=[...card.querySelectorAll(".topic-link")];
   const parent=normal([...card.querySelectorAll(".discipline,h3,.summary")].map(x=>x.textContent).join(" "));
   const parentMatch=!q||parent.includes(q),childMatch=links.some(a=>normal(a.textContent).includes(q));
   card.hidden=!(parentMatch||childMatch);if(!card.hidden)matches++;
   for(const a of links)a.hidden=!!q&&!parentMatch&&!normal(a.textContent).includes(q);
   if(details){if(q)details.open=!card.hidden&&(childMatch||parentMatch);else if(preSearch)details.open=preSearch.get(card)}
  }
  if(!q)preSearch=null;
  for(const topic of topics){topic.hidden=!!q&&!normal([topic.textContent,topic.dataset.searchParent||"",topic.dataset.searchTitle||""].join(" ")).includes(q);if(!topic.hidden)topicMatches++}
  for(const group of groups)group.hidden=![...group.querySelectorAll(".topic-catalogue-row")].some(t=>!t.hidden);
  for(const note of notes){
   const text=normal((note.dataset.researchSearch||"")+" "+note.textContent);
   const match=!q||q.split(/\s+/).every(word=>text.includes(word));
   const fieldOK=!field?.value||note.dataset.researchDomain===field.value;
   const statusOK=!status?.value||note.dataset.researchStatus===status.value;
   note.hidden=!(match&&fieldOK&&statusOK);if(!note.hidden)noteMatches++;
  }
  for(const g of document.querySelectorAll('.research-group')){
   const n=[...g.querySelectorAll('.research-entry')].filter(n=>!n.hidden).length;
   g.hidden=n===0;const badge=g.querySelector('[data-research-group-count]');if(badge)badge.textContent=n;
  }
  if(count)count.textContent=document.documentElement.lang==="ru"?noteMatches+" из "+notes.length:noteMatches+" of "+notes.length;
  empty.hidden=(active==="works"?matches:active==="topics"?topicMatches:noteMatches)!==0||(!q&&active==="research"&&!notes.length);
  rememberFilters();
 }
 function mode(next){
  active=next;
  input.placeholder=active==="research"?(document.documentElement.lang==="ru"?"Теорема, автор, формула…":"Theorem, author, formula…"):originalPlaceholder;
  for(const a of modes)a.setAttribute("aria-pressed",String(a.dataset.catalogueMode===active));
  for(const v of views)v.hidden=v.dataset.catalogueView!==active;
  filter();
 }
 input.addEventListener("input",filter);
 field?.addEventListener("change",filter);status?.addEventListener("change",filter);
 for(const a of modes)a.addEventListener("click",()=>{
  if(a.dataset.catalogueMode===active)return;
  const y=window.scrollY||0;
  try{history.replaceState({...history.state,catalogueY:y},"",location.href)}catch{}
  mode(a.dataset.catalogueMode);
  const u=new URL(location.href);u.searchParams.set("catalogue",active);u.searchParams.delete("researchAt");u.searchParams.delete("researchOffset");u.searchParams.delete("returnY");u.hash="";history.pushState({catalogueY:y},"",u);
  if(typeof window.scrollTo==="function")window.scrollTo({top:y,behavior:"instant"});
 });
 try{history.scrollRestoration="manual"}catch{}
 window.addEventListener("popstate",()=>{const v=new URLSearchParams(location.search).get("catalogue");mode(v==="notes"?"research":["works","topics","research"].includes(v)?v:"works");const y=history.state?.catalogueY;if(Number.isFinite(y))window.scrollTo({top:y,behavior:"instant"})});
 searchBox.hidden=false;tabs.hidden=false;const catalogueHash=window.__catalogueFragment||location.hash;mode(["notes","research"].includes(params.get("catalogue"))||catalogueHash.startsWith("#note-")||catalogueHash.startsWith("#research-")&&catalogueHash!=="#research-topics"?"research":params.get("catalogue")==="topics"||catalogueHash==="#research-topics"?"topics":"works");
 const researchAt=params.get("researchAt"),offset=Number(params.get("researchOffset"));
 // Restore actual viewport position, not a stale research heading. No automatic anchor jump on refresh.
 const navType=typeof performance!=="undefined"?performance.getEntriesByType("navigation")[0]?.type:"navigate";
 const returnY=params.get("returnY");
 const scrollKey=()=>location.pathname+"::catalogue:"+active;
 let sessionY=null;try{sessionY=sessionStorage.getItem(scrollKey())}catch{}
 const savedY=navType==="reload"&&sessionY!==null?Number(sessionY):history.state?.catalogueY;
 const validY=y=>y!==null&&y!==undefined&&Number.isFinite(Number(y))&&Number(y)>=0;
 const legacyFragment=window.__catalogueFragment||"";
 if(legacyFragment){
  const u=new URL(location.href);
  if(!u.searchParams.has("catalogue"))u.searchParams.set("catalogue",active);
  try{history.replaceState(history.state,"",u)}catch{}
 }
 const localeY=params.get("localeY");
 if(validY(localeY)){
  const u=new URL(location.href);for(const k of ["localeY","researchAt","researchOffset"])u.searchParams.delete(k);
  try{history.replaceState({...history.state,catalogueY:Number(localeY)},"",u)}catch{}
  requestAnimationFrame(()=>window.scrollTo({top:Number(localeY),behavior:"instant"}));
 }else if(active==="research"&&validY(returnY)){
  const u=new URL(location.href);u.searchParams.delete("returnY");
  try{history.replaceState({...history.state,catalogueY:Number(returnY)},"",u)}catch{}
  requestAnimationFrame(()=>window.scrollTo({top:Number(returnY),behavior:"instant"}));
 }else if((navType==="reload"||navType==="back_forward")&&validY(savedY)){
  requestAnimationFrame(()=>window.scrollTo({top:Number(savedY),behavior:"instant"}));
 }else if(researchAt||params.has("researchOffset")){
  const u=new URL(location.href);u.searchParams.delete("researchAt");u.searchParams.delete("researchOffset");
  try{history.replaceState(history.state,"",u)}catch{}
 }
 // Persist during scrolling; pagehide alone can occur too late during reload.
 let scrollWrite=0;
 function rememberCatalogue(){
  const y=window.scrollY||0;
  try{sessionStorage.setItem(scrollKey(),String(y))}catch{}
  try{history.replaceState({...history.state,catalogueY:y},"",location.href)}catch{}
 }
 window.addEventListener("scroll",()=>{
  try{sessionStorage.setItem(scrollKey(),String(window.scrollY||0))}catch{}
  if(!scrollWrite)scrollWrite=setTimeout(()=>{scrollWrite=0;rememberCatalogue()},100);
 },{passive:true});
 window.addEventListener("pagehide",rememberCatalogue);
 window.addEventListener("beforeunload",rememberCatalogue);
 document.addEventListener("click",e=>{
  const a=e.target.closest(".research-row");if(!a||e.ctrlKey||e.metaKey||e.shiftKey||e.altKey)return;
  const u=new URL(a.href,location.href);u.searchParams.set("returnY",String(Math.round(window.scrollY)));
  a.href=u.href;
 });
}

const researchReturn=document.querySelector('[data-research-return]');
if(researchReturn&&params.has("returnY")){
 const y=Number(params.get("returnY"));
 if(Number.isFinite(y)&&y>=0){const u=new URL(researchReturn.href,location.href);u.searchParams.set("returnY",String(y));researchReturn.href=u.href}
}
if(document.querySelector('.research-reader')){
 const y=params.get("localeY");
 if(y!==null||params.has("researchSection")){
  const u=new URL(location.href);for(const k of ["localeY","researchSection","researchOffset"])u.searchParams.delete(k);
  try{history.replaceState(history.state,"",u)}catch{}
  if(y!==null&&Number.isFinite(Number(y)))requestAnimationFrame(()=>restoreReaderPosition(Number(y)));
 }
}

// The native disclosure is overlaid, never changes header height.
document.addEventListener("click",e=>{
 const menu=document.querySelector(".other-langs");
 if(menu?.open&&!e.target.closest(".other-langs"))menu.open=false;
});
document.addEventListener("keydown",e=>{
 if(e.key==="Escape"){
  const menu=document.querySelector(".other-langs");
  if(menu?.open){menu.open=false;menu.querySelector("summary")?.focus({preventScroll:true})}
 }
});

 document.documentElement.classList.remove?.("reader-paint-pending");
