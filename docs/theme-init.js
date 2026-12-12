(()=>{let theme;try{theme=new URLSearchParams(location.search).get("theme")||localStorage.getItem("academic-theme")}catch{}if(theme==="dark")document.documentElement.dataset.theme="dark";document.documentElement.classList.add("theme-ready")})();
// Catalogue state is independent of a scroll target. Suppress native anchor jumps before layout.
(()=>{const h=location.hash;const q=new URLSearchParams(location.search);
 if(q.has("catalogue")||q.has("localeY")||q.has("reader")||/^#(?:research-|note-)/.test(h)){
  try{history.scrollRestoration="manual";window.__catalogueFragment=h;
   if(/^#(?:research-|note-)/.test(h)){const u=new URL(location.href);u.hash="";history.replaceState(history.state,"",u)}
  }catch{}
 }
})();
// Layout first; restore a reader fragment once after the deferred script.
(()=>{const h=location.hash;if(/^#(?:abstract|results|result-\d+|verification|materials|citation|history|rights|all|L\d+(?:-L\d+)?)$/.test(h)){
 try{const u=new URL(location.href);u.hash="";history.replaceState(history.state,"",u);window.__portalInitialFragment=h}catch{}
}})();
