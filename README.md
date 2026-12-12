# Mathematical research — Timur Bakhodirkhodzhaev

Papers, mathematical results and reproducible proofs.

[ORCID](https://orcid.org/0009-0009-0068-8582) · [Live publication index](https://timurautomation.github.io/mathematical-proofs/research-index.json) · [Scholarly pages](https://timurautomation.github.io/mathematical-proofs/) · [Contribution workflow](CONTRIBUTING.md)

The live site is built from the independent publication and research sources; the committed catalogue and overview below are the migration baseline.

![Research overview: versioned research works in reverse chronological order](assets/research-overview.svg)

The source repositories and exact published releases are linked directly below. Each research page provides a reader, proof evidence, citation information and version history. The table identifies registered version DOIs where available. Registration and formal verification are not independent peer review.

<!-- current-publications:start -->
| Work / source repository | Current release | Version DOI | English PDF | Research page |
|---|---|---|---|---|
| [Exact Broadcast Densities and Integer-Demand Domination Bounds on Grid Graphs](https://github.com/TimurAutomation/grid-domination-parameters) | [v2](https://github.com/TimurAutomation/grid-domination-parameters/releases/tag/v2) | — | [PDF](https://github.com/TimurAutomation/grid-domination-parameters/releases/download/v2/Article.en.pdf) | [Read](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/) |
| [Domination in Perforated and Recursive Graphs](https://github.com/TimurAutomation/recursive-perforated-graphs) | [v1.1](https://github.com/TimurAutomation/recursive-perforated-graphs/releases/tag/v1.1) | [10.5281/zenodo.25027697](https://doi.org/10.5281/zenodo.25027697) | [PDF](https://github.com/TimurAutomation/recursive-perforated-graphs/releases/download/v1.1/Article.en.pdf) | [Read](https://timurautomation.github.io/mathematical-proofs/recursive-perforated-graphs/) |
| [Sharp permutation-matrix support of semi-magic matrices over the field of three elements](https://github.com/TimurAutomation/myerson-permutation-matrix-support) | [v4](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/tag/v4) | — | [PDF](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/download/v4/Article.en.pdf) | [Read](https://timurautomation.github.io/mathematical-proofs/myerson/) |
| [Domination and Enumeration in Perforated Block Grids](https://github.com/TimurAutomation/domination-in-perforated-grids) | [v4](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v4) | — | [PDF](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v4/Article.en.pdf) | [Read](https://timurautomation.github.io/mathematical-proofs/domination/) |
| [Exact density and improved bounds for identifying codes in Archimedean grids](https://github.com/TimurAutomation/identifying-codes-archimedean) | [v1.0.0](https://github.com/TimurAutomation/identifying-codes-archimedean/releases/tag/v1.0.0) | — | [PDF](https://github.com/TimurAutomation/identifying-codes-archimedean/releases/download/v1.0.0/paper.pdf) | [Read](https://timurautomation.github.io/mathematical-proofs/identifying-codes/) |
<!-- current-publications:end -->

<!-- current-summaries:start -->
## [Exact Broadcast Densities and Integer-Demand Domination Bounds on Grid Graphs](https://github.com/TimurAutomation/grid-domination-parameters)

We study two local covering problems on grid graphs. For binary $(t,r)$ broadcasts on the truncated square tiling, we establish the unrestricted optimal densities $1/2$, $1/8$, $1/6$, and $1/16$ for parameter pairs $(2,2)$, $(3,1)$, $(3,2)$, and $(4,1)$, respectively. The lower bounds use square-cell obstructions, spatially cancelling corner inequalities, directed credits, and a capacitated Hall argument with four finite contradiction certificates. We also obtain an exact rectangular radius formula, clipped reception bounds, finite boundary transfers, and feasibility criteria for arbitrary positive strength and demand. Three previously proposed periodic constructions are verified explicitly. 

For integer-weight domination on Cartesian products of paths, a boundary-corrected rational packing strengthens a published fractional lower bound and yields strict improvement after rounding on sufficiently large rectangles. For each fixed rectangle we prove an eventually affine law in the integer demand along every optimal fractional denominator. The two graph models are distinct; their common theme is the use of local reception constraints and boundary geometry to control covering mass. The results are accompanied by formal proofs and exact finite certificates.

[Article and proof materials](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/) · [Current release](https://github.com/TimurAutomation/grid-domination-parameters/releases/tag/v2)

## [Domination in Perforated and Recursive Graphs](https://github.com/TimurAutomation/recursive-perforated-graphs)

We investigate the minimum cardinalities of dominating sets and independent dominating sets in two families of finite grid graphs. In the first family, each occupied cell of an arbitrary finite square-grid mask is replaced by an eight-vertex cycle, with adjacency inherited from the integer lattice. Fixing the selected corners reduces the remaining port choices to Boolean implications. If the forced closures are consistent and, in independent mode, the chosen corners are independent, the minimum extension has size $|C|+f+\nu(J)$, where $C$ is the corner set, $f$ counts forced selected ports and $\nu(J)$ is a maximum matching in a bipartite reachability graph. Minimizing over corner labels gives both domination numbers, with an exact criterion for their equality. This reduction does not require connectedness or bounded width.

For the finite Menger voxel graphs $G_n$, defined by ternary digit restrictions and face adjacency, we prove $\gamma(G_n)=i(G_n)=6$ for $n=1$ and $\gamma(G_n)=i(G_n)=4\cdot20^{n-1}+4$ for every $n\ge2$. The upper bound is attained by an independent parity construction; the unrestricted lower bound follows from a weighted neighborhood packing and a finite local verification valid at every level.

[Article and proof materials](https://timurautomation.github.io/mathematical-proofs/recursive-perforated-graphs/) · [Current release](https://github.com/TimurAutomation/recursive-perforated-graphs/releases/tag/v1.1)

## [Sharp permutation-matrix support of semi-magic matrices over the field of three elements](https://github.com/TimurAutomation/myerson-permutation-matrix-support)

For a semi-magic matrix over the three-element field $\mathbb{F}_3$, all row and column sums have a common value. Let $\beta(A)$ denote the minimum number of distinct permutation matrices with nonzero coefficients whose linear combination is $A$. We determine the worst-case value $\beta(n,3)$ exactly for every order $n\ge6$:


$$\beta(n,3)=\left\lceil\frac{4n}{3}\right\rceil.$$


Explicit extremal matrices attain the bound. The upper bound follows from a reduction to signed permutation lists and integer lifts, followed by integral bipartite flow and category-preserving rounding. In the exceptional cases, a deficient cut forces a repeated-row configuration; changing the sign budget and allocating balanced repairs gives a feasible factor. The mathematical supplement establishes the remaining cut inequalities, including the exceptional finite cases. This result improves the earlier general bound $2n$ and answers Myerson's question: $\beta(A)\le\lceil 3n/2\rceil$ in every positive order.

[Article and proof materials](https://timurautomation.github.io/mathematical-proofs/myerson/) · [Current release](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/tag/v4)

## [Domination and Enumeration in Perforated Block Grids](https://github.com/TimurAutomation/domination-in-perforated-grids)

Replace each occupied cell of a finite square grid by an eight-vertex cycle, joining neighboring blocks by three edges. Let $B$ be the number of blocks and let $\gamma,i$ denote the ordinary and independent domination numbers. For full $w$-by-$h$ rectangles, $w,h\ge3$, both numbers equal $2wh+1$ when $|w-h|\le1$, and $2wh+2$ otherwise. A staircase criterion characterizes equality at $2B+1$ for complete frames having exactly one source and one sink in each diagonal orientation. A connected family of complete-frame masks of fixed width 11 (without the uniqueness assumption) satisfies $i-\gamma\ge\lceil n/2\rceil-2$ for every $n\ge1$. An exact row-transfer recurrence computes both minima and counts their attaining subsets for arbitrary finite masks.

For full $m$-by-$m$ and $m$-by-$(m+1)$ rectangles, $m\ge3$, the numbers of minimum independent dominating sets are $8m-12$ and $4m-4$, respectively. Counts stabilize in several narrow strips; at width four the ordinary count is at least $2^{\lfloor(h-8)/3\rfloor}$ for $h\ge8$. Separately, a three-column perforated king strip of height $3h$ has $\gamma=i=h+1$ and exactly $\max(2,h)$ minimum sets in each mode, $h\ge1$. The proofs combine structural arguments with exact finite computations.

[Article and proof materials](https://timurautomation.github.io/mathematical-proofs/domination/) · [Current release](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v4)

## [Exact density and improved bounds for identifying codes in Archimedean grids](https://github.com/TimurAutomation/identifying-codes-archimedean)

We give a computer-assisted proof that the minimum density of a radius-one identifying code in the rhombitrihexagonal grid is $11/30$. The lower bound follows from an integer discharging certificate on adjacent triangle stars and matches a known periodic construction. We also obtain lower bounds $3183418181817/10^{13}$, $3560438128069/8276688000000$, and $41094989009/98155651209$ for the snub-square, truncated trihexagonal, and hexagonal grids, respectively. The certificates use finite local constraints, cancellation of overlap potentials, and verified obstructions to configurations of small surplus. We explain the passage from finite certificates to arbitrary codes on the infinite graphs, and identify limitations of two fixed-window discharging models.

[Article and proof materials](https://timurautomation.github.io/mathematical-proofs/identifying-codes/) · [Current release](https://github.com/TimurAutomation/identifying-codes-archimedean/releases/tag/v1.0.0)
<!-- current-summaries:end -->

<details>
<summary>Earlier Myerson manuscript and proof versions</summary>

[Historical integrated manuscript (59 pages; not a Hexagon publication)](https://github.com/TimurAutomation/myerson-permutation-matrix-support-hexagon/blob/373d77502a6570043228590c2f01b87619e82f15/article.pdf) · [Historical TeX](https://github.com/TimurAutomation/myerson-permutation-matrix-support-hexagon/blob/373d77502a6570043228590c2f01b87619e82f15/article.tex) · [Earlier proof/code release v1.0.2](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/tag/v1.0.2). See the current publication table for the superseding article and registered version DOI.

</details>

## Citation

Use the registered version DOI where available, and otherwise cite the exact GitHub release. Use the concept DOI only to identify the work across versions, not to cite a specific manuscript. The publication index preserves exact artifact identities and scholarly records.

## Open questions in the published identifying-codes snapshot

These are the questions remaining in the public v1.0.0 manuscript; this is not a claim about the latest unpublished research or an external priority verdict.

- [Identifying-code density of the snub square grid](https://github.com/lefttosolve2/open-math-agents/pull/91013)
- [Identifying-code density of the truncated trihexagonal grid](https://github.com/lefttosolve2/open-math-agents/pull/91033)
- [Identifying-code density of the hexagonal grid](https://github.com/lefttosolve2/open-math-agents/pull/91055)

## About

Independent mathematical research. AI assistance and verification scope are disclosed in the individual papers. Each work has its own source repository and license. The original research overview graphic is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); this does not change the licenses of linked works.
