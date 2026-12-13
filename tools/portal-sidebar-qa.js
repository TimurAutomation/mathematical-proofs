/* Run in the real browser on a detailed article after portal.js initializes.
 * Returns facts and exact topic URLs; caller compares against native source.
 * checkVisibility is required: closed details can have nonzero bounding boxes.
 */
(() => {
 const a=document.querySelector(".paper-aside"),h=document.querySelector(".paper-header");
 const facts=a?.querySelector(".article-facts"),c=a?.querySelector(".article-citation-disclosure");
 const visible=e=>!!e&&e.getBoundingClientRect().height>0&&e.checkVisibility({contentVisibilityAuto:true,visibilityProperty:true});
 const data={
  ready:document.readyState,pending:document.documentElement.classList.contains("reader-paint-pending"),
  version:facts?.querySelector("dd")?.textContent,
  facts:[...facts?.querySelectorAll("dt")||[]].map(n=>n.textContent),
  headerActions:h?.querySelectorAll(".paper-actions a").length,
  headerByline:h?.querySelector(".paper-byline")?.innerText,
  links:[...facts?.querySelectorAll("a")||[]].map(x=>[x.textContent,x.href]),
  topics:[...a?.querySelectorAll(".article-topics a.topic-link")||[]].map(x=>({text:x.textContent,href:x.href,visible:visible(x)})),
  oldTopics:document.querySelectorAll("article.manuscript>.catalogue-topics").length,
  citeOpen:c?.open,citeButton:visible(a?.querySelector(".article-cite-copy")),
  citeText:c?.querySelector("p")?.textContent,citeVisible:visible(c?.querySelector("p")),
  history:!!document.querySelector("#history"),open:document.querySelectorAll(".result-entry[open]").length,
  scrollWidth:document.documentElement.scrollWidth,width:innerWidth
 };
 const errors=[];
 function need(ok,message){if(!ok)errors.push(message)}
 need(data.ready==="complete"&&!data.pending,"Reader not ready");
 need(visible(facts)&&data.version&&data.facts.length>=1&&data.facts.length<=2,"Missing or redundant facts");
 need(data.headerActions===0&&data.headerByline,"Header duplicates resource actions or loses byline");
 need(data.oldTopics===0&&data.topics.every(x=>x.visible),"Topic navigation not directly visible");
 need(data.citeButton&&!data.citeOpen&&data.citeText&&!data.citeVisible,"Citation not compact or unavailable");
 need(!data.history&&!data.open,"Regressed current-only collapsed reader");
 need(data.scrollWidth<=data.width+3,"Horizontal overflow");
 need(new Set(data.links.map(x=>x[1])).size===data.links.length,"Duplicate resource URL");
 return {...data,errors};
})()
