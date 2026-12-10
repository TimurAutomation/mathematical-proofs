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
    const h=location.hash.slice(1);
    if(articleSections.length){
      u.searchParams.set("reader",validSection.test(h)?h:"abstract");
      const navY=navStart?navStart.getBoundingClientRect().top+window.scrollY:0;
      const below=window.scrollY>=navY&&navY>0;
      u.searchParams.set("position",String(Math.round(below?window.scrollY-navY:window.scrollY)));
      if(below)u.searchParams.set("relative","nav");
      if(h==="all")u.searchParams.set("readfrom",returnSection.slice(1));
      if(allCollapsed)u.searchParams.set("closed","1");
    }else if(document.querySelector('[data-catalogue-view="notes"]:not([hidden])'))u.searchParams.set("catalogue","notes");
    else if(document.querySelector('[data-catalogue-view="topics"]:not([hidden])'))u.searchParams.set("catalogue","topics");
    a.href=u.href;
  }
  const button=e.target.closest(".copy-bib");if(!button)return;
  const value=document.querySelector("#bibtex").textContent;
  const status=button.closest(".citation-box").querySelector(".copy-status");
  try{
    if(navigator.clipboard&&window.isSecureContext)await navigator.clipboard.writeText(value);
    else {const t=document.createElement("textarea");t.value=value;t.style.position="fixed";t.style.opacity="0";document.body.append(t);t.select();const ok=document.execCommand("copy");t.remove();if(!ok)throw Error("copy")}
    status.textContent=button.dataset.copied;
  }catch{const range=document.createRange();range.selectNodeContents(document.querySelector("#bibtex"));const sel=window.getSelection();sel.removeAllRanges();sel.addRange(range);status.textContent=button.dataset.fail}
});
const validSection=/^(?:abstract|results|result-\d+|verification|materials|citation|history|rights|all)$/;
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
  if(location.hash==="#all"||params.get("mode")==="full"){
    u.searchParams.set("mode","full");u.searchParams.set("readfrom",location.hash==="#all"?returnSection.slice(1):params.get("readfrom")||from)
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
const articleSections=[...document.querySelectorAll(".paper-text>section[id]")];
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
let returnSection=validSection.test(storedReturn)&&storedReturn!=="all"?"#"+storedReturn:"#abstract";
let allCollapsed=history.state?.portalClosed===true||params.get("closed")==="1";
function saveReaderState(hash=location.hash){
 try{const u=new URL(location.href);u.hash=hash;
  u.searchParams.delete("at");u.searchParams.delete("readfrom");u.searchParams.delete("closed");
  u.searchParams.delete("reader");u.searchParams.delete("position");u.searchParams.delete("relative");
  if(hash==="#all")u.searchParams.set("readfrom",returnSection.slice(1));
  if(allCollapsed)u.searchParams.set("closed","1");
  history.replaceState({...history.state,portalReturn:returnSection.slice(1),portalClosed:allCollapsed},"",u);renderedHash=hash
 }catch{}
}
const readToggle=document.querySelector(".all-sections");
function readingView(scroll=false){
 if(!articleSections.length)return;
 let hash;try{hash=decodeURIComponent(location.hash.slice(1))}catch{hash=""}
 const target=hash?document.getElementById(hash):null;
 const full=hash==="all";
 if(!full)returnSection=validSection.test(hash)?"#"+hash:"#abstract";
 if(readToggle){readToggle.textContent=full?readToggle.dataset.compactLabel:readToggle.dataset.fullLabel;readToggle.href=full?returnSection:"#all";readToggle.classList.toggle("is-full",full)}
 document.documentElement.classList.toggle("reader-full",full);
 if(modeNote)modeNote.textContent=full?modeNote.dataset.fullHelp:modeNote.dataset.compactHelp;
 const section=target?.closest(".paper-text>section")||articleSections[0];
 for(const item of articleSections)item.hidden=!full&&item!==section;
 if(full&&!fullSnapshot){fullSnapshot=[...document.querySelectorAll(".result-entry")].map(d=>[d,allCollapsed?false:d.open]);for(const [d] of fullSnapshot)d.open=true}
 if(!full&&fullSnapshot){for(const [d,open] of fullSnapshot)d.open=open;fullSnapshot=null}
 for(const a of navLinks){
  if(!a.classList.contains("all-sections")&&!full&&a.hash==="#"+(section.id==="rights"?"materials":section.id))a.setAttribute("aria-current","location");
  else if(a.classList.contains("all-sections")&&full)a.setAttribute("aria-current","location");
  else a.removeAttribute("aria-current");
 }
 const disclosure=target?.closest(".result-entry");
 if(!full&&allCollapsed)for(const d of document.querySelectorAll(".result-entry"))d.open=false;
 if(disclosure){disclosure.open=true;allCollapsed=false}
 const at=full&&validSection.test(initialAt||"")?document.getElementById(initialAt):null;initialAt=null;
 const scrollTarget=at||target;
 saveReaderState();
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
  if(location.hash!=="#all"){const hash=d.open?"#"+d.id:location.hash==="#"+d.id?"#results":location.hash;allCollapsed=!document.querySelector(".result-entry[open]");if(hash!==location.hash)returnSection=hash;saveReaderState(hash)}
  const delta=summary.getBoundingClientRect().top-top;if(Math.abs(delta)>1)window.scrollBy({top:delta,behavior:"instant"});
  return;
 }
 const button=e.target.closest("[data-results]");
 if(button){const open=button.dataset.results==="open";for(const d of document.querySelectorAll(".result-entry"))d.open=open;
  if(location.hash!=="#all"){allCollapsed=!open;if(!open){returnSection="#results";saveReaderState("#results")}else saveReaderState()}return}
 const a=e.target.closest("a[href^='#']");
 if(a&&articleSections.length&&!e.ctrlKey&&!e.metaKey&&!e.shiftKey&&!e.altKey&&validSection.test(a.hash.slice(1))){
  e.preventDefault();
  const destination=a.hash,oldY=window.scrollY;
  const navTop=(navStart||articleNav).getBoundingClientRect().top+oldY;
  // A sticky section switch should keep its tab bar in place. If the
  // reader was scrolled deep into an old section, the new section starts
  // at the bar, not at a stale offset in a shorter document.
  const y=Math.min(oldY,Math.max(0,navTop));
  if(destination!==location.hash){
   try{history.replaceState({...history.state,portalY:oldY},"",location.href)}catch{}
   const u=new URL(location.href);u.hash=destination;
   history.pushState({...history.state,portalY:y},"",u);
  }
  readingView(false);
  const result=/^#result-\d+$/.test(destination)?document.getElementById(destination.slice(1)):null;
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
 else if(location.hash&&location.hash!=="#all")document.getElementById(location.hash.slice(1))?.scrollIntoView({block:"start",behavior:"instant"});
});
window.addEventListener("hashchange",()=>{
 if(!articleSections.length||location.hash===renderedHash)return;
 readingView(true);
});
if(!articleSections.length&&initialFragment&&!/^#L\d+/.test(initialFragment)){
 const target=document.getElementById(initialFragment.slice(1));
 try{const u=new URL(location.href);u.hash=initialFragment;history.replaceState(history.state,"",u)}catch{}
 target?.scrollIntoView({block:"start",behavior:"instant"});
}
if(articleSections.length){
 const incoming=validSection.test(incomingReader||"")?incomingReader:null;
 const initial=incoming?"#"+incoming:initialFragment||location.hash;
 if(initial&&initial!==location.hash){
  try{const u=new URL(location.href);u.hash=initial;history.replaceState(history.state,"",u)}catch{}
 }
 if(incoming){
  readingView(false);
  const n=Number(incomingPosition);
  const base=incomingRelative==="nav"&&navStart?navStart.getBoundingClientRect().top+window.scrollY:0;
  if(incomingPosition!==null&&Number.isFinite(n))restoreReaderPosition(base+Math.max(0,n));
 }else readingView(Boolean(initial));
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
 const initial=new Map(cards.map(c=>[c,c.querySelector(".catalogue-topics")?.open]));
 let active="works";
 function filter(){
  const q=normal(input.value);let matches=0,topicMatches=0,noteMatches=0;
  for(const card of cards){
   const details=card.querySelector(".catalogue-topics"),links=[...card.querySelectorAll(".topic-link")];
   const parent=normal([...card.querySelectorAll(".discipline,h3,.summary")].map(x=>x.textContent).join(" "));
   const parentMatch=!q||parent.includes(q),childMatch=links.some(a=>normal(a.textContent).includes(q));
   card.hidden=!(parentMatch||childMatch);if(!card.hidden)matches++;
   for(const a of links)a.hidden=!!q&&!parentMatch&&!normal(a.textContent).includes(q);
   if(details){if(q)details.open=!card.hidden&&(childMatch||parentMatch);else details.open=initial.get(card)}
  }
  for(const topic of topics){topic.hidden=!!q&&!normal([topic.textContent,topic.dataset.searchParent||"",topic.dataset.searchTitle||""].join(" ")).includes(q);if(!topic.hidden)topicMatches++}
  for(const group of groups)group.hidden=![...group.querySelectorAll(".topic-catalogue-row")].some(t=>!t.hidden);
  for(const note of notes){note.hidden=!!q&&!normal(note.textContent).includes(q);if(!note.hidden)noteMatches++}
  empty.hidden=(active==="works"?matches:active==="topics"?topicMatches:noteMatches)!==0||(!q&&active==="notes"&&!notes.length);
 }
 function mode(next){
  active=next;
  for(const a of modes)a.setAttribute("aria-pressed",String(a.dataset.catalogueMode===active));
  for(const v of views)v.hidden=v.dataset.catalogueView!==active;
  filter();
 }
 input.addEventListener("input",filter);
 for(const a of modes)a.addEventListener("click",()=>mode(a.dataset.catalogueMode));
 searchBox.hidden=false;tabs.hidden=false;mode(params.get("catalogue")==="notes"||location.hash.startsWith("#note-")||location.hash==="#research-notes"?"notes":params.get("catalogue")==="topics"||location.hash==="#research-topics"?"topics":"works");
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
