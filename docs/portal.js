document.addEventListener("click",async(e)=>{
  const a=e.target.closest("a[data-language]");
  if(a&&/^#(?:abstract|results|result-\d+|verification|materials|citation|history|rights|all)$/.test(location.hash)){
    const u=new URL(a.href);u.hash=location.hash;
    if(location.hash==="#all")u.searchParams.set("readfrom",returnSection.slice(1));
    if(allCollapsed)u.searchParams.set("closed","1");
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
window.addEventListener("hashchange",lineRange);lineRange();

/* Progressive enhancement: real section anchors and native details are usable
   without scripting. With JS, keep one reading section in view. */
const articleSections=[...document.querySelectorAll(".paper-text>section[id]")];
const navLinks=[...document.querySelectorAll(".article-nav a[href^='#']")];
if(articleSections.length)document.documentElement.classList.add("reader-enhanced");
let fullSnapshot=null;
const storedReturn=history.state?.portalReturn||params.get("readfrom")||"";
let returnSection=validSection.test(storedReturn)&&storedReturn!=="all"?"#"+storedReturn:"#abstract";
let allCollapsed=history.state?.portalClosed===true||params.get("closed")==="1";
function saveReaderState(hash=location.hash){
 try{const u=new URL(location.href);u.hash=hash;
  u.searchParams.delete("at");u.searchParams.delete("readfrom");u.searchParams.delete("closed");
  if(hash==="#all")u.searchParams.set("readfrom",returnSection.slice(1));
  if(allCollapsed)u.searchParams.set("closed","1");
  history.replaceState({...history.state,portalReturn:returnSection.slice(1),portalClosed:allCollapsed},"",u)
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
 const section=target?.closest(".paper-text>section")||articleSections[0];
 for(const item of articleSections)item.hidden=!full&&item!==section;
 if(full&&!fullSnapshot){fullSnapshot=[...document.querySelectorAll(".result-entry")].map(d=>[d,allCollapsed?false:d.open]);for(const [d] of fullSnapshot)d.open=true}
 if(!full&&fullSnapshot){for(const [d,open] of fullSnapshot)d.open=open;fullSnapshot=null}
 for(const a of navLinks){
  if(!a.classList.contains("all-sections")&&!full&&a.hash==="#"+(section.id==="rights"?"materials":section.id))a.setAttribute("aria-current","location");
  else a.removeAttribute("aria-current");
 }
 const disclosure=target?.closest(".result-entry");
 if(!full&&allCollapsed)for(const d of document.querySelectorAll(".result-entry"))d.open=false;
 if(disclosure){disclosure.open=true;allCollapsed=false}
 const at=full&&validSection.test(params.get("at")||"")?document.getElementById(params.get("at")):null;
 const scrollTarget=at||target;
 saveReaderState();
 if(scroll&&scrollTarget)requestAnimationFrame(()=>scrollTarget.scrollIntoView({block:"start",behavior:"instant"}));
}
document.addEventListener("click",e=>{
 const skip=e.target.closest(".skip");
 if(skip&&articleSections.length){e.preventDefault();const visible=articleSections.find(s=>!s.hidden);const target=visible||document.getElementById("content");target.tabIndex=-1;target.focus({preventScroll:true});target.scrollIntoView({block:"start"});return}
 const summary=e.target.closest(".result-entry>summary");
 if(summary&&location.hash!=="#all"){const d=summary.parentElement;requestAnimationFrame(()=>{const hash=d.open?"#"+d.id:location.hash==="#"+d.id?"#results":location.hash;allCollapsed=!document.querySelector(".result-entry[open]");if(hash!==location.hash)returnSection=hash;saveReaderState(hash)})}
 const button=e.target.closest("[data-results]");
 if(button){const open=button.dataset.results==="open";for(const d of document.querySelectorAll(".result-entry"))d.open=open;
  if(location.hash!=="#all"){allCollapsed=!open;if(!open){returnSection="#results";saveReaderState("#results")}else saveReaderState()}return}
 const a=e.target.closest(".article-nav a[href^='#']");
 if(a&&a.hash===location.hash){e.preventDefault();readingView(true)}
});
window.addEventListener("hashchange",()=>readingView(true));
readingView(Boolean(location.hash));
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
 if(themeButton){themeButton.setAttribute("aria-pressed",String(dark));themeButton.querySelector("span").textContent=dark?"☀":"☾"}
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
