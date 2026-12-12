# Parallel scientific publication workflow

One GitHub Pages site, independent changes. A public branch or PR is **already public**. Only use this repository for explicitly approved public research summaries, published article metadata and public site code. Local proof sources, private snapshots, internal queue/state/logs and credentials must never be copied here.

## Agent quick start

From an up-to-date portal checkout:

    python tools/portal-contribute.py start work myerson release-v5 --path ../myerson-v5
    python tools/portal-contribute.py start note m13-k6 new-result --path ../k6-update

Work in the newly created checkout, not the shared checkout. For a publication edit only `publications/<slug>.json`; for a note append to `research-notes/records/<id>.json` and optionally add a public author summary at `research-notes/<id>/rN.md`. A new public source summary must be an explicitly approved publication, never an internal proof file. Pin its immutable public commit and hash in the research revision. Existing public revisions, tags, note sources and evidence files are immutable. If a new note source is not yet remotely accessible, push the reviewed public text commit on the task branch before attaching its immutable pin; do not merge until the complete PR passes.

The publication file contains config, canonical catalogue identity, release history, registration receipt metadata, status and topic mappings. One scoped contribution adds or updates BOTH Publications and Topics atomically from that same file. These views are cumulative projections of every accepted publication record in the latest main, not separate hand-edited lists. The build must preserve unrelated articles and topics; static CI checks every localized catalogue against the entire canonical registry, including each article's topic links and actual topic routes. Never replace an aggregate catalogue with a worker's local snapshot. Do not copy other publications or update common generated files. For an existing work preserve its order fields; new English-only work uses order and catalogue_order 100 (ties ordered by slug). Other templates require portal maintenance.

Existing publication workers can import only their own bundle from a legacy local candidate (dry-run by default, add --apply to write the assigned file):

    python tools/portal-contribute.py import-work ../old-publication-candidate --apply

For an already reviewed public note event with its next public revision number and immutable public evidence pin:

    python tools/portal-contribute.py append-note ../reviewed-public-event.json --apply

These commands never import a whole-site snapshot, never copy private evidence, and never push. Private note intake is a separate workflow.

Local preview is optional and isolated:

    python tools/portal-contribute.py preview --output ../preview-myerson-v5 --inputs ../public-cache

Use a distinct preview destination and cache per worker. Serve the resulting docs locally. Never stage this preview.

A local presentation screenshot is not the publication contribution. First prepare the actual publications/<slug>.json with all scoped topics, source commit, statement hashes and actual release evidence. Draft candidates may stay local with unestablished fields; never fabricate published tags, dates or DOI registration, and never submit those incomplete records. For new topic-bearing works supply explicit config.topic_definitions taken from the manuscript. Provide source links in the manuscript or config.reference_sources keyed by bibliography item; print-only citations need explicit config.reference_print_only reasons. Before declaring local acceptance, inspect actual article and topic text, Citation, Materials, Rights, History and proof links. The existing static QA checks duplicate captions, source coverage and license links; browser review remains required for visual/interactive acceptance. Common renderer fixes must be integrated in their own portal/TASK scope, not as article HTML overrides. For a first-version draft, the ordinary released-site builder must still reject missing release identities. Use the same preview CLI with --local-record OWN_WORKTREE/publications/SLUG.json --base-site NATIVE_BUILT_DOCS --local-reader REVIEWED_NATIVE_ARTICLE_DIRECTORY --listen-port FREE_PORT. It verifies the actual scoped record, manuscript/reader and statement pins, native reader sections, source and license links, local materials and shared assets, then serves the normal Publications and Topics catalogue with one clearly marked draft on loopback only. No public metadata, release, generated source or proof archive changes. Check both catalogue views and follow the article/topic/PDF links; a screenshot or separately opened article is not sufficient. For an actual released contribution, use the normal native preview and public scope gate.

Make as many local commits as needed; stage only the assigned file(s). Before submission:

    python tools/portal-contribute.py sync
    python tools/portal-contribute.py check
    python tools/portal-contribute.py submit --approved --title "Update Myerson public release"

`sync` merges current main into your branch. If another agent finished first, their accepted changes stay in main and your work remains separate. Resolve real conflicts only within your ownership; no force push, no wholesale replacement, no reset of a peer's changes. The owner authorization flag is an assertion by the operator, not a permission grant. PR validation checks the current combined tree, and merge only after checks pass. Use squash merge or normal merge; article versions, note revisions and site commit identity are separate.

## Authoritative inputs and generated outputs

- `publications/*.json`: one authoritative bundle per public work.
- `research-notes/records/*.json`: append-only published history per research ID. New records have seed_order null; seed ordering is immutable. A revision of a note does not create an article version.
- `portal-source/catalogue.json`: shared catalogue defaults; portal maintainer only.
- `tools/portal-*.json` aggregate catalogue/status/history/topic/note/registration files and root `research-index.json` are compatibility projections. The generator rematerializes them from independent sources; **do not edit them as sources**.
- `docs/` HTML, raw evidence and generated assets, manifest and generated root index are build projections. Existing tracked copies are legacy release snapshots and fallback assets, not an agent contribution. GitHub Pages Actions builds the latest combined main. The live catalogue is authoritative; old committed site snapshots are not automatically updated by ordinary PRs.

Common template changes belong to `portal/<task>` and the portal maintainer. The CI scope check prevents accidental cross-owner writes but does not authenticate separate agents sharing the same GitHub account. All credentials remain subject to the owner's authorization. Do not use the maintainer branch to evade a scoped PR.

## Integration and deployment

The same immutable Git source pins used before migration are fetched into a fresh cache, validated, and replayed offline. CI checks the whole combined site, not just a changed fragment. A failed build never deploys. PRs cannot deploy. Main deployments are serialized, and the final freshness check skips superseded SHAs. The live `deployment.json` records the exact source commit.

Pages cutover is deliberately separate: retain legacy main/docs until the new main validation succeeds on a clean GitHub runner. Set GitHub Pages source to Actions and repository variable PORTAL_PAGES_MODE=actions only then; dispatch the workflow on main. Verify deployed SHA via deployment.json. Protect main with required portal-validation (strict up-to-date), require pull requests, disallow force pushes/deletion; no automatic bypass for agents. The owner may authorize merge of a passing PR. For rollback, revert the faulty source change through PR; the previous successful Pages deployment remains available while validation is red.

The first migration keeps every old public record and article asset unchanged. The one-time migration script is not an ordinary editing path. Private mathematical note intake continues outside this repository.
