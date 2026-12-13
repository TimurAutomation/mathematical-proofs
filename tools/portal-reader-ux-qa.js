/* Deterministic controller regression test. DOM geometry is mocked: not visual/browser QA. */
const assert=require("node:assert/strict"),fs=require("node:fs"),vm=require("node:vm"),path=require("node:path");
const root=path.resolve(__dirname,".."),code=fs.readFileSync(path.join(root,"docs/portal.js"),"utf8");
const loc=new URL("https://local.test/myerson/index.html"),handlers=[],windowHandlers={};
let scrolls=[],prevented=0;
const window={scrollY:0,addEventListener:(n,f)=>{(windowHandlers[n]??=[]).push(f)},scrollTo:o=>{scrolls.push(["to",o.top,o.behavior]);window.scrollY=o.top},scrollBy:o=>{scrolls.push(["by",o.top,o.behavior]);window.scrollY+=o.top}};
const classes=new Set(),classList={add:n=>classes.add(n),contains:n=>classes.has(n),remove:n=>classes.delete(n),toggle:(n,on)=>on?classes.add(n):classes.delete(n)};
function element(id,section){
 return {id,hidden:false,open:false,attributes:{},dataset:{},classList:{contains:()=>false,toggle:()=>{}},
  setAttribute(n,v){this.attributes[n]=v},removeAttribute(n){delete this.attributes[n]},
  closest(s){return s===".paper-text>section"?(section||this):(s===".result-entry"||s===".result-entry, .theorem-reader details[id^='subresult-']")&&section?this:null},
  scrollIntoView(o){scrolls.push(["element",id,o.behavior])}
 };
}
const sections=["abstract","results","verification","materials","citation","rights"].map(id=>element(id)),ids=Object.fromEntries(sections.map(s=>[s.id,s]));
const results=[element("result-1",ids.results),element("result-2",ids.results)];results[0].open=false;
for(const d of results)ids[d.id]=d;
ids.all=element("all");ids.all.closest=()=>null;
ids["reading-nav-start"]={getBoundingClientRect:()=>({top:480-window.scrollY})};
const nav={getBoundingClientRect:()=>({top:Math.max(0,480-window.scrollY)})};
function anchor(hash,full=false){
 let href=hash;
 return {dataset:full?{fullLabel:"Read continuously",compactLabel:"Back to sections"}:{},
  classList:{contains:n=>full&&n==="all-sections",toggle:()=>{}},attributes:{},
  get href(){return href},set href(x){href=x},get hash(){return new URL(href,loc.href).hash},
  getAttribute(n){return n==="href"?href:null},setAttribute(n,v){this.attributes[n]=v},removeAttribute(n){delete this.attributes[n]},
  closest(s){return s==="a[href]"||s==="a[href^='#']"?this:null}
 };
}
const navLinks=sections.slice(0,5).map(s=>anchor("#"+s.id)),toggle=anchor("#all",true);navLinks.push(toggle);
const modeNote={dataset:{fullHelp:"full help",compactHelp:"section help"}};
const doc={documentElement:{lang:"en",classList,dataset:{}},activeElement:null,
 addEventListener:(n,f)=>{if(n==="click")handlers.push(f)},
 querySelector:s=>({".article-nav":nav,".reading-mode-note":modeNote,".all-sections":toggle,".result-entry[open]":results.find(d=>d.open)}[s]||null),
 querySelectorAll:s=>s===".paper-text>section[id]"?sections:s===".article-nav a[href^='#']"?navLinks:s===".result-entry"?results:[],
 getElementById:id=>ids[id]||null
};
const history={state:null,replaceState(s,_,u){this.state=s;loc.href=String(u)},pushState(s,_,u){this.state=s;loc.href=String(u)}};
const context={document:doc,window,history,location:loc,URL,URLSearchParams,requestAnimationFrame:f=>f(),console};
vm.runInNewContext(code,context,{filename:"portal.js"});
async function click(target){
 const e={target,preventDefault:()=>{prevented++}};
 for(const h of handlers)await h(e);
}
const visible=()=>sections.filter(s=>!s.hidden).map(s=>s.id);
const cases=[];
(async()=>{
 assert.deepEqual(visible(),sections.map(s=>s.id));assert(results.every(d=>!d.open));assert(classes.has("reader-full"));cases.push("initial continuous reading");
 for(const name of ["results","verification","materials","citation","abstract"]){
  window.scrollY=1600;scrolls=[];prevented=0;
  await click(navLinks.find(a=>a.hash==="#"+name));
  assert.equal(prevented,1);
  assert.deepEqual(visible(),[name]);assert.deepEqual(scrolls,[["to",480,"instant"]]);
  cases.push("stable sticky nav "+name);
 }
 window.scrollY=65;scrolls=[];
 await click(navLinks[1]);assert.deepEqual(scrolls,[]);cases.push("unscrolled header preserved");
 await click(navLinks[0]);scrolls=[];await click(toggle);
 assert.equal(loc.hash,"#all");assert.equal(visible().length,sections.length);
 assert(results.every(d=>!d.open));assert(classes.has("reader-full"));assert.equal(modeNote.textContent,"full help");assert.equal(scrolls.length,0);
 cases.push("continuous mode all sections, collapsed results");
 scrolls=[];await click(toggle);assert.equal(loc.hash,"#abstract");assert.deepEqual(visible(),["abstract"]);assert(!classes.has("reader-full"));assert.equal(scrolls.length,0);cases.push("return from continuous mode");
 loc.hash="#result-2";windowHandlers.hashchange.forEach(f=>f());assert.deepEqual(visible(),["results"]);assert(results[1].open);
 scrolls=[];await click(toggle);await click(toggle);assert.equal(loc.hash,"#result-2");assert.equal(scrolls.at(-1)[0],"element");assert.equal(scrolls.at(-1)[1],"result-2");cases.push("deep result restored");
 const summary={parentElement:results[1],getBoundingClientRect:()=>({top:200}),closest:s=>s===".result-entry>summary"?summary:null};
 scrolls=[];await click(summary);assert(!results[1].open);assert.equal(loc.hash,"#results");assert.equal(scrolls.length,0);cases.push("disclosure toggles without scroll");
 // Same-page links from outside the nav must follow the same controller.
 window.scrollY=35;scrolls=[];await click(anchor("#citation"));
 assert.deepEqual(visible(),["citation"]);assert.equal(scrolls.length,0);
 cases.push("same-page secondary link preserves header position");
 const lng={href:"https://local.test/ru/myerson/index.html",closest(s){return s==="a[data-language]"||s==="a[href]"?this:null},getAttribute(n){return n==="href"?this.href:null}};
 window.scrollY=0;scrolls=[];await click(lng);
 const target=new URL(lng.href);assert.equal(target.hash,"");assert.equal(target.searchParams.get("reader"),"citation");assert.equal(target.searchParams.get("position"),"0");assert.equal(scrolls.length,0);
 cases.push("locale navigation preserves section without fragment jump");
 // The popstate/hashchange pair is handled once.
 const oldState=history.state;loc.hash="#verification";history.state={...oldState,portalY:65,portalReturn:"verification"};window.scrollY=200;scrolls=[];
 windowHandlers.popstate.forEach(f=>f());windowHandlers.hashchange.forEach(f=>f());
 assert.deepEqual(visible(),["verification"]);assert.deepEqual(scrolls,[["to",65,"instant"]]);
 cases.push("back-forward single position restore");
 // Check actual generated catalogue and article markup.
 const H=JSON.parse(fs.readFileSync(path.join(root,"tools/portal-release-history.json"),"utf8"));
 const research=JSON.parse(fs.readFileSync(path.join(root,"tools/portal-research-status.json"),"utf8"));
 const locales=JSON.parse(fs.readFileSync(path.join(root,"tools/portal-reading-labels.json"),"utf8"));
 const idx=JSON.parse(fs.readFileSync(path.join(root,"research-index.json"),"utf8"));
 for(const lang of Object.keys(locales)){
  const dir=lang==="en"?"":lang,home=fs.readFileSync(path.join(root,"docs",dir,"index.html"),"utf8");
  for(const row of idx.projects){
   const slug=new URL(row.landing_url).pathname.split('/').filter(Boolean).at(-1),match=home.match(new RegExp('<li data-work="'+slug+'">([\\s\\S]*?)</li>'));
   assert(match,slug+lang);const release=H[slug].find(v=>v.tag===row.release);const status=research[slug];
   assert(release&&release.tag===status.tag);
   assert(!match[1].includes("data-release-state="),slug+" technical status in scientific card");
   assert(!match[1].includes('data-publication-profile=')&&!match[1].includes('data-scientific-status=')&&!match[1].includes('data-research-stage='),slug+lang);
   assert(!match[1].includes('class="language-availability"'),slug+lang);
   assert(match[1].includes('PDF'),slug+lang);
  }
  assert(home.includes(locales[lang].recursive_summary),lang);
  assert(!home.includes('class="publication-formats"')&&!home.includes('class="catalogue-note"'),lang);
  assert(/<header class="home-intro"><h1>[^<]+<\/h1><\/header>/.test(home),lang);
  assert(home.includes('class="sr-only" for="research-search"')&&home.includes('class="locale-chevron"')&&home.includes('class="moon-icon"'),lang);
  cases.push("localized catalogue "+lang);
 }
 console.log(JSON.stringify({status:"PASS_CONTROLLER_AND_MARKUP",cases,real_browser:"NOT_RUN",boundary:"Mocked layout; actual rendering and scroll behavior require browser acceptance."},null,2));
})().catch(e=>{console.error(e);process.exitCode=1});
