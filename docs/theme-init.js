(()=>{let theme;try{theme=new URLSearchParams(location.search).get("theme")||localStorage.getItem("academic-theme")}catch{}if(theme==="dark")document.documentElement.dataset.theme="dark";document.documentElement.classList.add("theme-ready")})();
// Layout first; restore a reader fragment once after the deferred script.
(()=>{const h=location.hash;if(/^#(?:abstract|results|result-\d+|verification|materials|citation|history|rights|all|L\d+(?:-L\d+)?)$/.test(h)){
 try{const u=new URL(location.href);u.hash="";history.replaceState(history.state,"",u);window.__portalInitialFragment=h}catch{}
}})();
