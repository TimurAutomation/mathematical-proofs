/* Run in the real browser on a detailed article after portal.js initializes.
 * Returns facts and exact topic URLs; caller compares against native source.
 * checkVisibility is required: closed details can have nonzero bounding boxes.
 */
(() => {
 const a=document.querySelector(".paper-aside"),h=document.querySelector(".paper-header");
 const facts=a?.querySelector(".article-facts"),c=a?.querySelector(".article-cite-copy"),fallback=a?.querySelector(".article-citation-fallback");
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
  blockOrder:[...a?.children||[]].map(n=>n.className),citeButton:visible(c),
  citeText:c?.dataset.citation,citeVisible:visible(fallback),citeCount:a?.querySelectorAll(".article-cite-copy").length,citeDisclosure:a?.querySelectorAll("details").length,doiClass:a?.querySelector(".article-doi-link")?.classList.contains("article-fact-link"),
  history:!!document.querySelector("#history"),open:document.querySelectorAll(".result-entry[open]").length,
  scrollWidth:document.documentElement.scrollWidth,width:innerWidth
 };
 const errors=[];
 function need(ok,message){if(!ok)errors.push(message)}
 need(data.ready==="complete"&&!data.pending,"Reader not ready");
 need(visible(facts)&&data.version&&data.facts.length===1,"Missing or redundant facts");
 need(data.headerActions===0&&data.headerByline,"Header duplicates resource actions or loses byline");
 need(data.oldTopics===0&&data.topics.every(x=>x.visible),"Topic navigation not directly visible");
 need(data.citeButton&&data.citeCount===1&&data.citeDisclosure===0&&data.citeText&&!data.citeVisible,"Citation action not singular or unavailable");
 need(!data.topics.length||data.blockOrder[0].includes("article-topics"),"Topics must precede article metadata");
 need(!data.links.some(x=>x[1].startsWith("https://doi.org/"))||data.doiClass,"DOI must use the same action style");
 need(!data.history&&!data.open,"Regressed current-only collapsed reader");
 need(data.scrollWidth<=data.width+3,"Horizontal overflow");
 need(new Set(data.links.map(x=>x[1])).size===data.links.length,"Duplicate resource URL");
 return {...data,errors};
})()
