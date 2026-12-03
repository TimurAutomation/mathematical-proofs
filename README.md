# Mathematical research — Timur Bakhodirkhodzhaev

Papers, mathematical results and reproducible proofs.

[ORCID](https://orcid.org/0009-0009-0068-8582) · [Publication index](research-index.json)

![Research overview: identifying codes, permutation-matrix support, domination and enumeration](assets/research-overview.svg)

Each project below links its own preprint, evidence and release. The articles are not presented as peer-reviewed publications.

## Identifying codes on Archimedean grids

A computer-assisted proof of the exact identifying-code density $11/30$ for the rhombitrihexagonal grid, with improved lower bounds for three other Archimedean grids.

[Paper and certificates](https://github.com/TimurAutomation/identifying-codes-archimedean/releases/tag/v1.0.0) · [Source repository](https://github.com/TimurAutomation/identifying-codes-archimedean) · [Lean formalization](https://github.com/TimurAutomation/identifying-codes-archimedean/pull/1)

## Domination and enumeration in perforated grids

Three related papers study the domination number, independent domination number and optimal-set multiplicities in periodically perforated square grids and a separate king-graph model. They extend the known finite Sierpinski carpet result (OEIS A291775).

- [Domination in perforated block grids: structural extensions of the Sierpinski carpet graph (OEIS A291775)](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v1.1.1/structural-paper.pdf): exact minima on full coarse rectangles with w,h ≥ 3 (2wh+1 when the dimensions differ by at most one, 2wh+2 otherwise) and a staircase criterion for framed masks; a connected family at fixed coarse width 11 has an unbounded additive gap between independent and ordinary domination.
- [Counting minimum dominating sets in perforated grids derived from the Sierpinski carpet graph](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v1.1.1/enumeration-paper.pdf): exact independent optimum counts 8m−12 on m×m and 4m−4 on m×(m+1), m ≥ 3, eventual stabilization on narrow strips, and exponential growth of ordinary optimum counts at coarse width four.
- [Domination and minimum dominating-set counts in a periodic perforated king graph](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v1.1.1/king-paper.pdf): on the defined three-column graph of height 3h, both minima are h+1, with max(2,h) optimal subsets; all ordinary minima are independent.

Earlier scholarly versions: [structural preprint, Hexagon v2](https://hexagonmath.org/2612.00045v2) · [enumeration, Zenodo version DOI](https://doi.org/10.5281/zenodo.24774415) · [MathWorld reference to structural v1](https://mathworld.wolfram.com/PerforatedBlockGridGraph.html).

[Source repository](https://github.com/TimurAutomation/domination-in-perforated-grids) · [Formal statements](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/v1.1.1/ChallengeAll.lean) · [Verification supplement](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/v1.1.1/publication/VERIFICATION-SUPPLEMENT.md) · [Current release v1.1.1](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v1.1.1) · [Release history](https://github.com/TimurAutomation/domination-in-perforated-grids/releases)

## Myerson's permutation matrix problem

Sharp permutation-matrix support of semi-magic matrices over $\mathbb F_3$: the exact worst-case number of distinct permutation matrices with nonzero coefficients is $\beta(n,3)=\lceil4n/3\rceil$ for every $n\ge6$. This answers and sharpens [Gerry Myerson's question](https://mathoverflow.net/a/499014). The complete Lean proof accompanies the ten-page preprint; v1.0.1 adds three mathematical figures without changing the theorem.

[Paper (PDF)](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/download/v1.0.1/article.pdf) · [Source repository](https://github.com/TimurAutomation/myerson-permutation-matrix-support) · [Release v1.0.1](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/tag/v1.0.1) · [Lean theorem](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/9d451a6db26de444766d9028a0406528c2e67970/ExactSupportSolutionDev.lean) · [BibTeX](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/9d451a6db26de444766d9028a0406528c2e67970/CITATION.bib)

## Citation and archives

Cite the individual article and its versioned source release. For the enumeration paper only, the registered Zenodo version 1.1 DOI is [10.5281/zenodo.24774415](https://doi.org/10.5281/zenodo.24774415). The [concept DOI](https://doi.org/10.5281/zenodo.24699662) identifies its version series. The Myerson and identifying-codes entries currently have no confirmed public DOI; use their release links. The machine-readable index records the known identifiers without treating distinct papers as one deposit.

## Open questions

- [Identifying-code density of the snub square grid](https://github.com/lefttosolve2/open-math-agents/pull/91013)
- [Identifying-code density of the truncated trihexagonal grid](https://github.com/lefttosolve2/open-math-agents/pull/91033)
- [Identifying-code density of the hexagonal grid](https://github.com/lefttosolve2/open-math-agents/pull/91055)

## About

Independent mathematical research. AI assistance and verification scope are disclosed in the individual papers. Each work has its own source repository and license. The original research overview graphic is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); this does not change the licenses of linked works.
