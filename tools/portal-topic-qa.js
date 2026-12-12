/* Scoped catalogue controller test: actual shipped JS, mocked DOM; not browser geometry. */
const assert=require("node:assert/strict"),vm=require("node:vm"),fs=require("node:fs"),path=require("node:path");
const root=path.resolve(__dirname,".."),code=fs.readFileSync(path.join(root,"docs/portal.js"),"utf8");
const mk=(textContent="",dataset={})=>({textContent,dataset,hidden:false,open:false,attributes:{},events:{},setAttribute(n,v){this.attributes[n]=v},addEventListener(n,f){this.events[n]=f},querySelector(){return null},querySelectorAll(){return []}});
const input=mk(),empty=mk();input.value="";
const search=mk();search.hidden=true;search.querySelector=s=>s==="input"?input:empty;
const buttons=["works","topics"].map(x=>mk("",{catalogueMode:x})),views=["works","topics"].map(x=>mk("",{catalogueView:x}));
const tab=mk();tab.hidden=true;tab.querySelectorAll=()=>buttons;
const a=mk("Menger domination"),b=mk("Fixed-corner matching"),c=mk("Rectangle domination");
function card(title,links,open=false){const detail=mk();detail.open=open;const el=mk(title);el.querySelector=s=>s===".catalogue-topics"?detail:null;el.querySelectorAll=s=>s===".topic-link"?links:[mk(title)];return {el,detail}}
const r=card("Recursive graphs",[a,b],false),d=card("Perforated block grids",[c]),m=card("Myerson matrices",[]);
const topicRows=[mk("Menger domination",{searchParent:"Recursive graphs"}),mk("Fixed-corner matching",{searchParent:"Recursive graphs"}),mk("Rectangle domination",{searchParent:"Perforated block grids"}),mk("Myerson matrices",{searchParent:"Myerson matrices"})];
const groups=[[topicRows[0],topicRows[1]],[topicRows[2]],[topicRows[3]]].map(rows=>{const el=mk();el.querySelectorAll=()=>rows;return el});
const document={documentElement:{lang:"en",dataset:{},classList:{add(){},toggle(){}}},addEventListener(){},getElementById(){return null},
 querySelector:s=>({".catalogue-search":search,".catalogue-views":tab}[s]||null),
 querySelectorAll:s=>({".paper-list>li":[r.el,d.el,m.el],".topic-catalogue-row":topicRows,"[data-catalogue-view]":views,".topic-catalogue-group":groups}[s]||[])};
const ctx={document,window:{addEventListener(){}},location:new URL("https://local.test/"),URL,URLSearchParams,history:{state:null,pushState(){}},requestAnimationFrame:f=>f(),console};
vm.runInNewContext(code,ctx);
assert(!tab.hidden&&!search.hidden&&!views[0].hidden&&views[1].hidden&&!r.detail.open&&!d.detail.open);
r.detail.open=true;buttons[1].events.click();buttons[0].events.click();assert(r.detail.open);r.detail.open=false;
buttons[1].events.click();assert(views[0].hidden&&!views[1].hidden&&buttons[1].attributes["aria-pressed"]==="true");
input.value="MENGER";input.events.input();assert(!topicRows[0].hidden&&topicRows.slice(1).every(t=>t.hidden)&&!empty.hidden===false);assert(!r.el.hidden&&d.el.hidden&&m.el.hidden&&!a.hidden&&b.hidden);
buttons[0].events.click();assert(!views[0].hidden&&views[1].hidden&&!r.el.hidden&&!empty.hidden===false);
input.value="Recursive graphs";input.events.input();assert(!topicRows[0].hidden&&!topicRows[1].hidden&&topicRows.slice(2).every(t=>t.hidden));
input.value="no result";input.events.input();assert(empty.hidden===false&&topicRows.every(t=>t.hidden)&&[r,d,m].every(x=>x.el.hidden));
buttons[1].events.click();assert(!empty.hidden);
input.value="";input.events.input();assert(empty.hidden&&topicRows.every(t=>!t.hidden)&&!r.detail.open&&!d.detail.open);
const idx=JSON.parse(fs.readFileSync(path.join(root,"docs/topics.json"),"utf8"));
const spec=JSON.parse(fs.readFileSync(path.join(root,"tools/portal-topics.json"),"utf8"));
const portfolio=JSON.parse(fs.readFileSync(path.join(root,"research-index.json"),"utf8"));
const expectedPaths=Object.entries(spec).flatMap(([work,rows])=>rows.map(r=>work+"/"+r.slug+"/index.html")).sort();
assert.deepEqual(idx.topics.map(t=>t.path).sort(),expectedPaths);
assert.equal(new Set(expectedPaths).size,expectedPaths.length);
const works=portfolio.projects.map(r=>new URL(r.landing_url).pathname.split('/').filter(Boolean).at(-1));
assert(Object.keys(spec).every(w=>works.includes(w)));
const expectedRows=expectedPaths.length+works.filter(w=>!spec[w]?.length).length;
for(const lang of ["en","ru","es","ja","zh-Hans","zh-Hant"]){
 const html=fs.readFileSync(path.join(root,"docs",lang==="en"?"":lang,"index.html"),"utf8");
 assert.equal((html.match(/class="topic-catalogue-row"/g)||[]).length,expectedRows);
 assert(!html.includes('class="catalogue-topics" open'));
 assert(html.includes('data-catalogue-mode="works"')&&html.includes('data-catalogue-mode="topics"'));
}
for(const t of idx.topics){
 const html=fs.readFileSync(path.join(root,"docs",t.path),"utf8"),st=JSON.parse(fs.readFileSync(path.join(root,"docs",t.work,"statements.json"),"utf8"));
 assert(html.includes('id="definitions"')&&html.includes('id="result"')&&html.includes('id="proof"'));
 assert(!html.includes('name="citation_doi"'));
 assert(st.version_id===t.version_id&&t.statement_ids.every(id=>st.statements.some(x=>x.id===id)));
}
console.log("PASS dual-mode catalogue, child search, parent search, no-results, reset, all six homepages, all "+expectedPaths.length+" exact topic identity bindings; mocked DOM only");
