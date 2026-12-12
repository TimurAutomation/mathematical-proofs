import ast,html,json,re,importlib
from pathlib import Path
p=Path(__file__).resolve().parents[1]
source=(p/"tools/build-portal.py").read_text(encoding="utf8")
tree=ast.parse(source)
defs=[x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name in ("visible_notes","notes_catalogue")]
assert len(defs)==2
scope={"re":re,"NOTES":{"schema":"research-notes/v1","notes":[]},"L":{"en":{},"ru":{}},"C":{},"indexing":"preview_noindex","READ_UI":json.loads((p/"tools/portal-reading-labels.json").read_text(encoding="utf8")),"E":html.escape,"date":lambda d,l:d}
scope.update(live=importlib.import_module('portal-live'),LIVE=[],progress_block=lambda *args:'',relative=lambda a,b:b)
exec(compile(ast.Module(body=defs,type_ignores=[]),"<note-check>","exec"),scope)
note={"id":"qa-only","date":"2026-12-10","title":"Synthetic control <script>","text":"Not a research result.","lang":"en","visibility":"draft","status":"conjecture"}
scope["NOTES"]["notes"]=[note]
assert "Conjecture" in scope["notes_catalogue"]("en","index.html") and "&lt;script&gt;" in scope["notes_catalogue"]("en","index.html")
scope["indexing"]="release_primary_indexable"
assert not scope["visible_notes"]()
scope["NOTES"]["notes"]=[{**note,"visibility":"published"}]
try:scope["visible_notes"]()
except AssertionError:pass
else:raise AssertionError("unapproved published note accepted")
scope["NOTES"]["notes"]=[{**note,"visibility":"published","owner_approval":"synthetic-test","publication_date":"2026-12-10"}]
assert len(scope["visible_notes"]())==1
scope["NOTES"]["notes"]*=2
try:scope["visible_notes"]()
except AssertionError:pass
else:raise AssertionError("duplicate note id accepted")
for l in ("en","ru","es","ja","zh-Hans","zh-Hant"):
 page=(p/"docs"/("index.html" if l=="en" else l+"/index.html")).read_text(encoding="utf8")
 assert 'data-catalogue-mode="research"' in page and 'data-catalogue-view="research"' in page
 assert "Synthetic control" not in page
assert json.loads((p/"tools/portal-notes.json").read_text(encoding="utf8"))["notes"]==[]
print("PASS: preview draft, conjecture label, escaped text, release draft exclusion, approval, duplicate ID and 6 locales. Synthetic controls not stored.")
