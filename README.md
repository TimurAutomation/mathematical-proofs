# Mathematical research — Timur Bakhodirkhodzhaev

An index of mathematical research, papers, reproducible certificates, formal proofs, and open directions. The original source repositories are canonical. This index does not duplicate their proof trees or imply that external review has been completed.

## Published mathematical research

| Research | Result | Paper and evidence |
|---|---|---|
| Perforated grid domination and enumeration (M11) | Eight groups of results on ordinary and independent domination, exact counts, unbounded connected separation, and periodic king strips. | [Repository](https://github.com/TimurAutomation/perforated-grid-domination) · [v1.0.0 (1 Dec 2026)](https://github.com/TimurAutomation/perforated-grid-domination/releases/tag/v1.0.0) · [Exact theorem index](https://github.com/TimurAutomation/perforated-grid-domination/blob/34ab0f066a8edf42c7ce961e86ef002cf82b0023/publication/THEOREMS.md) |
| Identifying codes on Archimedean grids (M07) | Computer-assisted exact density 11/30 for the rhombitrihexagonal grid and improved lower bounds for three other grids. | [Repository](https://github.com/TimurAutomation/identifying-codes-archimedean) · [v1.0.0](https://github.com/TimurAutomation/identifying-codes-archimedean/releases/tag/v1.0.0) · [Formalization PR #1](https://github.com/TimurAutomation/identifying-codes-archimedean/pull/1) |

### Perforated grids — three papers

- [Structural domination: A/B/C/F](https://github.com/TimurAutomation/perforated-grid-domination/releases/download/v1.0.0/structural-paper.pdf)
- [Enumeration of minimum dominating sets: D/E/G](https://github.com/TimurAutomation/perforated-grid-domination/releases/download/v1.0.0/enumeration-paper.pdf)
- [Periodic perforated king strips: H](https://github.com/TimurAutomation/perforated-grid-domination/releases/download/v1.0.0/king-paper.pdf)

M11 has a complete 386-module clean source build, with recorded kernel acceptance for the named main targets; E has a composite receipt. The original OEIS A291775 problem is already solved by earlier work. These are extensions, not a first-solution claim. The separate Palomar modular port is not yet fully verified.

M07 has reproducible exact certificates and an analytical infinite-grid argument. The published Lean supplement proves the lower-bound derivation with five explicitly disclosed computational axioms; a full kernel-only proof is a separate task.

## Open directions and submitted research

| Topic | Public reference |
|---|---|
| Snub square identifying codes | [Left to Solve proposal #91013](https://github.com/lefttosolve2/open-math-agents/pull/91013) |
| Truncated trihexagonal identifying codes | [Left to Solve proposal #91033](https://github.com/lefttosolve2/open-math-agents/pull/91033) |
| Hexagonal identifying codes | [Left to Solve proposal #91055](https://github.com/lefttosolve2/open-math-agents/pull/91055) |
| Rhombitrihexagonal result | [LemmaTrail draft #28](https://github.com/JanBartos6/LemmaTrail/pull/28) · [QED.bot thread #1](https://qed.bot/thread?id=1) |

Proposals, drafts, and submissions are not acceptance. See the [research catalogue](RESEARCH-INDEX.md) for all portfolio topics and [machine-readable index](research-index.json) for fixed source references.

## Authorship and reuse

Timur Bakhodirkhodzhaev, independent researcher. GPT-6.2 assistance is disclosed in the individual research repositories. Source licenses and manuscript licenses are governed by each linked release; this index does not relicense third-party work or unpublished research. Machine verification is not peer review.