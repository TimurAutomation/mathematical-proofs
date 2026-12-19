"""Cross-surface publication regression: local data only, no network or publication.
Use the same exact identities for repository, reader, release and archive checks.
"""
from pathlib import Path
from html.parser import HTMLParser
from urllib.parse import urlsplit,unquote,quote
from xml.etree import ElementTree as ET
import hashlib,json,re,copy
from datetime import date,datetime

def require(condition,reason):
    if not condition:raise ValueError(reason)
def read(p):return json.loads(Path(p).read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def unique(rows,key):
    result={}
    for x in rows:
        k=x[key];require(k not in result,"duplicate "+key+": "+str(k));result[k]=x
    return result
def assets(rows,digest_key="sha256"):
    result={}
    for k,a in unique(rows,"name").items():
        digest=a[digest_key].removeprefix("sha256:")
        require(re.fullmatch(r"[a-f0-9]{64}",digest) and type(a["size"]) is int and a["size"]>0,"invalid asset identity: "+k)
        result[k]=(a["size"],digest)
    require(bool(result),"empty assets")
    return result

def catalogue_rows(index,history,registered):
    require(index.get("schema")=="research-portfolio/2","unknown current catalogue schema")
    rows=unique(index["projects"],"id");byurl=unique(list(rows.values()),"repository")
    unique(list(rows.values()),"landing_url")
    versions=set();dois=set();found_reg=set()
    for repo,p in byurl.items():
        v=p["current_publication"];slug=v["landing_url"].rstrip("/").rsplit("/",1)[1]
        tag=v["release_tag"];commit=v["source_commit"]
        require((p["release"],p["doi"],p["landing_url"])==(tag,v["doi"],v["landing_url"]),"current root identity")
        require(repo.endswith("/"+p["id"]) and v["release_url"]==repo+"/releases/tag/"+tag,"release repository binding")
        require(re.fullmatch(r"[a-f0-9]{40}",commit) and v.get("release_commit",commit)==commit,"exact source commit")
        ident=(repo,tag,commit);require(ident not in versions,"duplicate version");versions.add(ident)
        h=unique(history[slug],"tag")[tag]
        require(h["url"]==v["release_url"] and h["published_at"]==v["release_published_at"],"release history identity")
        require(assets(v["assets"])==assets(h["assets"],"digest"),"release assets mismatch")
        for a in v["assets"]:
            require(a["url"]==repo+"/releases/download/"+tag+"/"+quote(a["name"],safe=""),"release file URL")
        days=[date.fromisoformat(v[k]) for k in ("first_manuscript_date","first_public_article_date","revision_date")]
        offset=v.get("release_date_timezone_offset_minutes",0)
        require(type(offset) is int and -720<=offset<=840,"invalid release calendar offset")
        from datetime import timezone,timedelta
        days.append(datetime.fromisoformat(v["release_published_at"].replace("Z","+00:00")).astimezone(timezone(timedelta(minutes=offset))).date())
        require(days==sorted(days),"publication chronology")
        require(v["peer_review_status"]=="independent_peer_review_not_established","unsupported peer review claim")
        require(v["landing_status"]=="local_candidate_not_deployed","false deployment claim")
        d=registered.get(slug)
        if d:
            found_reg.add(slug)
            require(v["doi"]==d["doi"] and v["concept_doi"]==d["concept_doi"] and v["doi"]!=v["concept_doi"] and v["doi"] not in dois,"version/concept DOI identity")
            dois.add(v["doi"])
            require(v["version"]==d["version"] and v["release_url"]==d["release_url"] and d["state"]=="findable" and v["doi_status"]=="registered_findable" and v["doi_registered_utc"]==d["registered_utc"],"registration identity or state")
            require(v["publication_status"]=="github_and_zenodo_public" and assets(v["assets"])==assets(d["assets"]),"registered artifact set")
            require(v["doi_url"]==d["doi_url"]=="https://doi.org/"+v["doi"],"DOI resolver")
        else:
            require(v["doi"] is None and v["doi_status"]=="not_established" and v["publication_status"]=="github_public","unestablished DOI promoted")
    require(found_reg==set(registered),"orphan registration")
    return byurl

class Meta(HTMLParser):
    def __init__(self,body):
        super().__init__(convert_charrefs=True);self.meta={};self.links=[];self.feed(body)
    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        if tag=="meta" and "name" in a:
            key=a["name"]
            require(key not in self.meta,"duplicate meta "+key)
            self.meta[key]=a.get("content")
        if tag=="link":self.links.append(a)

def site_file(root,base,url):
    require(url.startswith(base),"wrong site origin")
    u=urlsplit(url)
    require(not u.query and not u.fragment,"unexpected file URL query/fragment")
    p=(root/unquote(u.path[len(urlsplit(base).path):])).resolve()
    require(p.is_relative_to(root.resolve()),"site path escape")
    return p/"index.html" if p.is_dir() else p

def overview_svg(site):
    """Render the repository overview from the current catalogue, never a hand-maintained count."""
    from html import escape
    from textwrap import wrap
    rows=sorted(site["works"],key=lambda w:w["work"]["datePublished"],reverse=True)
    y=87; body=[]
    for w in rows:
        title=w["work"]["name"]
        lines=wrap(title,width=63,break_long_words=False,break_on_hyphens=False)
        h=max(70,23*len(lines)+36)
        body.append(f'<g data-work="{escape(w["id"],quote=True)}"><rect x="28" y="{y}" width="844" height="{h}" rx="8" fill="#f3f6f9"/><rect x="28" y="{y}" width="6" height="{h}" rx="3" fill="#325f8b"/>')
        for i,line in enumerate(lines):
            body.append(f'<text x="47" y="{y+25+23*i}" font-size="17" font-weight="700">{escape(line)}</text>')
        body.append(f'<text x="851" y="{y+25}" font-size="15" font-weight="600" text-anchor="end">{escape(w["work"]["datePublished"])}</text>')
        body.append(f'<text x="851" y="{y+49}" font-size="14" text-anchor="end" fill="#475569">Version {escape(w["version"])}</text></g>')
        y+=h+11
    h=y+10
    return '\n'.join([f'<svg xmlns="http://www.w3.org/2000/svg" width="900" height="{h}" viewBox="0 0 900 {h}" role="img" aria-labelledby="title desc">',
        '<title id="title">Mathematical research overview</title>',
        f'<desc id="desc">{len(rows)} research works. Newest publications first. Each row gives the title, first publication date and current version.</desc>',
        f'<rect width="900" height="{h}" rx="14" fill="#ffffff"/>',
        '<g font-family="Arial, Helvetica, sans-serif" fill="#17283c">',
        '<text x="28" y="38" font-size="26" font-weight="700">Mathematical research</text>',
        f'<text x="28" y="65" font-size="16" fill="#475569">{len(rows)} versioned research works · articles and evidence</text>',
        *body,'</g></svg>',''])

def catalogue_table(index,site):
    rows=unique(index["projects"],"repository")
    lines=["| Work / source repository | Current release | Version DOI | English PDF | Research page |","|---|---|---|---|---|"]
    for w in site["works"]:
        p=rows[w["repository"]];v=p["current_publication"]
        name=unquote(urlsplit(w["work"]["encoding"]["contentUrl"]).path.rsplit("/",1)[-1])
        pdfs=[a for a in v["assets"] if a["name"]==name]
        require(len(pdfs)==1,"catalogue primary PDF differs from current work: "+p["id"])
        pdf=pdfs[0]
        doi="["+v["doi"]+"]("+v["doi_url"]+")" if v["doi"] else "\u2014"
        lines.append("| ["+w["work"]["name"]+"]("+p["repository"]+") | ["+v["release_tag"]+"]("+v["release_url"]+") | "+doi+" | [PDF]("+pdf["url"]+") | [Read]("+v["landing_url"]+") |")
    return "\n".join(lines)

def reference_table(index,site):
    rows=unique(index["projects"],"repository")
    lines=["| Work | Current version citation | Concept DOI (all versions) | Research page |","|---|---|---|---|"]
    for w in site["works"]:
        v=rows[w["repository"]]["current_publication"]
        citation="["+v["doi"]+"]("+v["doi_url"]+")" if v["doi"] else "["+v["release_tag"]+"]("+v["release_url"]+")"
        concept="["+v["concept_doi"]+"](https://doi.org/"+v["concept_doi"]+")" if v["doi"] else "\u2014"
        lines.append("| "+w["work"]["name"]+" | "+citation+" | "+concept+" | [Read]("+v["landing_url"]+") |")
    return "\n".join(lines)

def replace_table(text,table):
    start="<!-- current-publications:start -->";end="<!-- current-publications:end -->"
    require(text.count(start)==text.count(end)==1,"missing/duplicate catalogue markers")
    before,rest=text.split(start,1);_,after=rest.split(end,1)
    return before+start+"\n"+table+"\n"+end+after

def repository_summaries(site):
    """Use the exact original abstracts instead of an independent edited theorem list."""
    blocks=[]
    for w in site["works"]:
        blocks.append("## ["+w["work"]["name"]+"]("+w["repository"]+")")
        blocks.append(w["abstracts"]["en"].strip())
        blocks.append("[Article and proof materials]("+w["work"]["url"]+") · [Current release]("+w["release"]+")")
    return "\n\n".join(blocks)

def replace_block(text,name,body):
    start="<!-- "+name+":start -->";end="<!-- "+name+":end -->"
    require(text.count(start)==text.count(end)==1,"missing/duplicate "+name+" markers")
    before,rest=text.split(start,1);_,after=rest.split(end,1)
    return before+start+"\n"+body+"\n"+end+after

def robots_policy(profile,primary):
    require(profile in ("preview_noindex","release_primary_indexable"),"unknown indexing profile")
    return "index,follow" if profile=="release_primary_indexable" and primary else "noindex,nofollow"

def validate_site(root,index,history,registered,site,manifest,readme):
    byrepo=catalogue_rows(index,history,registered)
    base=site["site"];D=Path(root)/"docs"
    works=unique(site["works"],"repository")
    require(site["works"]==sorted(site["works"],key=lambda w:w["work"]["datePublished"],reverse=True),"research chronology")
    require((Path(root)/"assets/research-overview.svg").read_text(encoding="utf8")==overview_svg(site),"repository overview drift")
    require(set(works)==set(byrepo),"site/root work population")
    require(replace_table(readme,catalogue_table(index,site))==readme,"root README current table drift")
    require(replace_block(readme,"current-summaries",repository_summaries(site))==readme,"root README summary drift")
    for w in site["works"]:
        resource=(registered.get(w["id"]) or {}).get("resource_type","publication-preprint")
        require(resource in ("publication-preprint","publication"),"unsupported native publication type")
        require(w["status"]==("publication" if resource=="publication" else "preprint") and w["work"]["abstract"]==w["abstracts"]["en"],"unsupported site work status or abstract")
    reference=(Path(root)/"RESEARCH-INDEX.md").read_text(encoding="utf8")
    require(replace_table(reference,reference_table(index,site))==reference,"root reference index drift")
    primary=set()
    for p in byrepo.values():
        v=p["current_publication"];w=works[p["repository"]];s=w["work"];doi=v["doi"]
        require((w["release"],w["version"],w["release_published_at"],s["url"],s["datePublished"],s["dateModified"])==(v["release_url"],v["version"],v["release_published_at"],v["landing_url"],v["first_public_article_date"],v["revision_date"]),"site current identity/dates")
        require((w["doi"] or {}).get("value")==doi and (s.get("identifier") or {}).get("value")==doi,"site DOI drift")
        if doi:require(w["doi"]["concept_doi"]==v["concept_doi"] and w["doi"]["status"]=="registered_findable","site concept/state drift")
        d=w["discovery"];vid=v["landing_url"]+"#version-"+quote(v["release_tag"],safe="")+"-"+v["source_commit"]
        require(d["version_id"]==vid,"version ID collision or drift")
        require(all(a["source_commit"]==v["source_commit"] for a in d["readers"]),"reader source commit drift")
        require(all(a["commit"]==v["source_commit"] for a in w["abstract_sources"].values()),"abstract source commit drift")
        require(all(any(k.split("/",2)[1]==a["commit"] and k.split("/",2)[2]==a["path"] for k in manifest["sources"]) for a in w["abstract_sources"].values()),"abstract source absent from manifest")
        statements=read(site_file(D,base,d["statements_url"]))
        require((statements["version_id"],statements["release_tag"],statements["source_commit"])==(vid,v["release_tag"],v["source_commit"]),"statement version drift")
        meta=read(site_file(D,base,d["metadata_url"]))
        require(meta["@context"]=="https://schema.org" and all(meta.get(k)==v for k,v in s.items()),"JSON-LD identity drift")
        require(s["author"]["name"]=="Timur Bakhodirkhodzhaev" and s["author"]["@id"]=="https://orcid.org/0009-0009-0068-8582","author identity drift")
        expected={a["name"]:(a["size"],a["sha256"]) for a in v["assets"] if a["name"].endswith(".pdf")}
        actual={}
        for pdf in w["pdfs"]:
            f=site_file(D,base,pdf["url"]);b=f.read_bytes()
            require(f.name not in actual,"duplicate site PDF")
            actual[f.name]=(len(b),sha(b))
            require(actual[f.name]==(pdf["bytes"],pdf["sha256"]),"site PDF checksum")
        require(actual==expected,"site release PDF population")
        for lang,url in w["reader_pages"].items():
            f=site_file(D,base,url);primary.add(f.relative_to(D).as_posix());h=Meta(f.read_text(encoding="utf8"))
            require([a.get("href") for a in h.links if a.get("rel")=="canonical"]==[url],"canonical locale")
            alts=[(a.get("hreflang"),a.get("href")) for a in h.links if a.get("rel")=="alternate" and a.get("hreflang")]
            require(len(alts)==len(w["reader_pages"])+1 and dict(alts)=={**w["reader_pages"],"x-default":w["reader_pages"]["en"]},"hreflang identity")
            if lang=="en":
                require(h.meta.get("citation_doi")==doi and h.meta.get("citation_pdf_url")==s["encoding"]["contentUrl"] and h.meta.get("citation_title")==s["name"],"Highwire citation identity")
                require(h.meta.get("citation_author")==s["author"]["name"] and h.meta.get("citation_language")=="en","Highwire author/language")
                pub=(w["doi"]["registered_utc"][:10] if doi else s["datePublished"]).replace("-","/")
                require(h.meta.get("citation_publication_date")==pub,"Highwire date")
            else:require(not any(k.startswith("citation_") for k in h.meta),"duplicate scholarly identity on translation")
        bib=(D/w["id"]/"citation.bib").read_text(encoding="utf8")
        require("author = {Bakhodirkhodzhaev, Timur}," in bib and "title = {"+s["name"]+"}," in bib,"BibTeX author/title")
        if doi:require("doi = {"+doi+"}" in bib and "url = {"+v["doi_url"]+"}" in bib,"BibTeX identity")
        else:require("doi =" not in bib,"unestablished BibTeX DOI")
    ns={"s":"http://www.sitemaps.org/schemas/sitemap/0.9"}
    urls=[e.text for e in ET.parse(D/"sitemap.xml").findall("s:url/s:loc",ns)]
    require(len(urls)==len(set(urls)),"duplicate sitemap URL")
    sitemap={site_file(D,base,u).relative_to(D).as_posix() for u in urls}
    locales=set(read(Path(root)/"tools/portal-locales.json"))
    require(locales and "en" in locales and all(set(w["reader_pages"])<=locales for w in works.values()),"site catalogue language population")
    roots={(l+"/" if l!="en" else "")+"index.html" for l in locales}
    topic_paths=set()
    topic_index=read(D/"topics.json")
    require(topic_index["schema"]=="timur-automation/topic-index/v1" and topic_index["topics"]==manifest.get("topic_pages"),"topic projection mismatch")
    for topic in topic_index["topics"]:
        w=next((x for x in site["works"] if x["id"]==topic["work"]),None)
        require(w is not None,"unknown topic parent")
        records=read(site_file(D,base,w["discovery"]["statements_url"]))
        require(topic["source_commit"]==records["source_commit"] and topic["source_version"]==records["version"] and topic["release_tag"]==records["release_tag"] and topic["version_id"]==records["version_id"] and topic["work_id"]==records["work_id"],"topic version identity")
        expected={r["id"] for r in records["statements"] if r["language"]=="en" and r["number"] in topic["results"]}
        require(expected and expected==set(topic["statement_ids"]),"topic exact result binding")
        f=site_file(D,base,topic["url"]);path=f.relative_to(D).as_posix()
        require(path==topic["path"] and path not in topic_paths,"topic path collision")
        topic_paths.add(path)
        h=Meta(f.read_text(encoding="utf8"))
        require([a.get("href") for a in h.links if a.get("rel")=="canonical"]==[topic["url"]],"topic canonical")
        require(not any(k.startswith("citation_") for k in h.meta),"topic creates duplicate article citation")
    require(sitemap==primary|roots|topic_paths,"sitemap primary population")
    generated=set(manifest["generated_pages"])
    require(len(generated)==len(manifest["generated_pages"]) and sitemap<=generated,"invalid generated routes")
    actual_html={p.relative_to(D).as_posix() for p in D.rglob("*.html")}
    verification={"googlea538e0d1e59d3bf4.html"}
    require(actual_html==generated|{"404.html"}|verification,"HTML population outside manifest")
    require((D/next(iter(verification))).read_bytes()==b"google-site-verification: googlea538e0d1e59d3bf4.html","Google verification bytes")
    profile=manifest["discovery"]["indexing"]
    require(manifest["publication"]=="local_candidate","deployment not established by local build")
    for path in generated:
        h=Meta((D/path).read_text(encoding="utf8"))
        require(h.meta.get("robots")==robots_policy(profile,path in sitemap),"indexing policy mismatch: "+path)
    require(Meta((D/"404.html").read_text(encoding="utf8")).meta.get("robots")=="noindex,nofollow","indexable 404")
    atom={"a":"http://www.w3.org/2005/Atom"}
    try:feed=ET.parse(D/"atom.xml").getroot()
    except ET.ParseError as e:raise ValueError("invalid Atom") from e
    entries=feed.findall("a:entry",atom)
    require(len(entries)==len(works),"Atom population")
    entry_map=unique([{"id":e.findtext("a:id",namespaces=atom),"node":e} for e in entries],"id")
    for w in site["works"]:
        e=entry_map[w["work"]["@id"]]["node"]
        require(e.findtext("a:title",namespaces=atom)==w["work"]["name"] and e.findtext("a:summary",namespaces=atom)==w["abstracts"]["en"] and e.findtext("a:published",namespaces=atom)==w["first_work_published_at"] and e.findtext("a:updated",namespaces=atom)==max(w["release_published_at"],(w["doi"] or {}).get("registered_utc","")),"Atom work drift")
    return {"works":len(works),"release_assets":sum(len(p["current_publication"]["assets"]) for p in byrepo.values()),"registered_versions":len(registered),"primary":len(sitemap),"technical":len(generated-sitemap)}

def validate_native(index,registered,receipt,release_receipt,cache,check_bytes=True):
    """Transfer check on actual retained GitHub/Zenodo metadata, not fixtures."""
    obs=[o for i in receipt["items"] for o in i["observations"]]
    routes=unique([{"key":(e["surface"],e["query"]),"row":e} for e in receipt["evidence"]],"key")
    for o in obs:
        key=(o["surface"],o["query"])
        if key[0] in ("repo-traffic","zenodo-impact"):
            require(routes[key]["row"]["status"]=="OK","non-OK native receipt")
    gh=unique([o["data"] for o in obs if o["surface"]=="repo-traffic"],"repo")
    z=unique([o["data"] for o in obs if o["surface"]=="zenodo-impact" and o["query"]==o["data"]["doi"].rsplit(".",1)[-1]],"doi")
    tags=unique(release_receipt["entries"],"url")
    n=0;k=0
    for p in index["projects"]:
        v=p["current_publication"];repo=p["repository"].removeprefix("https://github.com/")
        r=unique(gh[repo]["releases"],"tag_name")[v["release_tag"]]
        require(r["published_at"]==v["release_published_at"] and assets(r["assets"],"digest")==assets(v["assets"]),"native GitHub asset identity")
        n+=len(r["assets"])
        if not v["doi"]:continue
        d=registered[v["landing_url"].rstrip("/").rsplit("/",1)[-1]]
        rr=tags[v["release_url"]]
        require(rr["status"]=="PUBLISHED_VERIFIED" and rr["tag_object"]["sha"]==v["source_commit"] and assets(rr["release"]["assets"],"digest")==assets(v["assets"]),"native release tag identity")
        zz=z[v["doi"]]
        require(zz["conceptdoi"]==v["concept_doi"] and zz["title"]==d["title"],"native Zenodo identity")
        files=unique(zz["files"],"key");a=unique(d["assets"],"name")
        require(set(files)==set(a),"native Zenodo file population")
        for name,f in files.items():
            require((f["size"],f["checksum"])==(a[name]["size"],a[name]["zenodo_checksum"]),"native Zenodo checksum")
            if check_bytes:
                row=[r for r in cache["rows"] if r["record"]==v["doi"].rsplit(".",1)[-1] and r["file"]==name]
                require(len(row)==1 and row[0]["matched"],"missing exact local cache")
                b=Path(row[0]["local_path"]).read_bytes()
                require((len(b),sha(b),"md5:"+hashlib.md5(b).hexdigest())==(f["size"],a[name]["sha256"],f["checksum"]),"cross-provider local byte mismatch")
            k+=1
    return {"github_assets":n,"zenodo_assets":k,"local_bytes_verified":check_bytes}

def run(root):
    root=Path(root)
    return validate_site(root,read(root/"research-index.json"),read(root/"tools/portal-release-history.json"),read(root/"tools/portal-doi-registration.json")["works"],read(root/"docs/research-index.json"),read(root/"portal-build-manifest.json"),(root/"README.md").read_text(encoding="utf8"))

if __name__=="__main__":
    print(json.dumps(run(Path(__file__).resolve().parents[1])))
