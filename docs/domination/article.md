# Domination and Enumeration in Perforated Block Grids

> Research summaries and statements · v3 · en
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/domination/
> Source commit: f2fd4612909b33a6b9c7dc2a5bb011b0df37e36e
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/f2fd4612909b33a6b9c7dc2a5bb011b0df37e36e/publication/readers/README.en.md)

## Manuscript abstract

Replace each occupied cell of a finite square grid by an eight-vertex cycle, joining neighboring blocks by three edges. Let $B$ be the number of blocks and let $\gamma,i$ denote the ordinary and independent domination numbers. For full $w$-by-$h$ rectangles, $w,h\ge3$, both numbers equal $2wh+1$ when $|w-h|\le1$, and $2wh+2$ otherwise. A staircase criterion characterizes equality at $2B+1$ for complete frames having exactly one source and one sink in each diagonal orientation. A connected family of complete-frame masks of fixed width 11 (without the uniqueness assumption) satisfies $i-\gamma\ge\lceil n/2\rceil-2$ for every $n\ge1$. An exact row-transfer recurrence computes both minima and counts their attaining subsets for arbitrary finite masks.

For full $m$-by-$m$ and $m$-by-$(m+1)$ rectangles, $m\ge3$, the numbers of minimum independent dominating sets are $8m-12$ and $4m-4$, respectively. Counts stabilize in several narrow strips; at width four the ordinary count is at least $2^{\lfloor(h-8)/3\rfloor}$ for $h\ge8$. Separately, a three-column perforated king strip of height $3h$ has $\gamma=i=h+1$ and exactly $\max(2,h)$ minimum sets in each mode, $h\ge1$. The proofs combine structural arguments with exact finite computations.

## Statement guide

**Keywords:** domination number; independent domination number; perforated block grids; minimum dominating sets; transfer matrix.



Definitions: $B=|H|$ counts coarse cells. A complete frame contains the entire boundary of a coarse rectangle with $w,h\ge3$; a full rectangle contains all its cells. A minimum set has least cardinality among all eligible sets, not merely inclusion-minimal. Ordinary domination uses the closed neighborhood and does not require independence; the independent mode also forbids adjacent selected vertices. Counts are distinct subsets, not symmetry classes. In one diagonal orientation a source lacks west and north neighbors; a sink lacks east and south neighbors. The other diagonal orientation is obtained by reflection. The king strip uses Chebyshev rather than Manhattan adjacency; it has three columns and deletes the middle-column vertex of each triple of rows. A tight cover here has cardinality $2B+1$. A lower bound is not an exact value. The full English article defines the staircase support conditions and the finite premises. The symbols $\gamma,i$ denote the two minima, and $c_o,c_i$ their respective numbers of minimizing subsets. The king strip has no wrap-around edges. Here $H$ is the finite set of occupied coarse cells, and a port is a side midpoint of the eight-vertex block. The numbers $s,t$ count sources and sinks; $s',t'$ count them after reflecting one coordinate.

## Results

Exact statements from v3. Definitions and notation are in the canonical article; linked formal targets do not imply that each whole theorem is a single compared declaration.

### 1. Bounds for domination and independent domination

[English article, p. 6](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=6)


For every finite $H$,


$$
2B\leq\gamma(G(H))\leq i(G(H))\leq 2B+\min(s+t,s'+t').
$$



### 2. Domination bounds for complete frames

[English article, p. 6](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=6)


For a complete frame, $\gamma\ge2B+1$. If each pair of opposite extreme corners contains a blocked corner (the inward diagonal block is missing), then $\gamma\ge2B+2$. Under this blocked-corner condition, if $\min(s+t,s'+t')=2$, then $\gamma=i=2B+2$.


Formal targets: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionGeneral.lean#L21-L34), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionFrontier.lean#L17-L32), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionResidual.lean#L48-L66)

### 3. Staircase criterion for framed masks with unique diagonal extrema

[English article, p. 7](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=7)


Suppose a complete frame has exactly one source and one sink in each diagonal orientation. Then $\gamma=i\in\{2B+1,2B+2\}$, with $\gamma=i=2B+1$ if and only if at least one of the four normalized staircase orientations is admissible.


Formal targets: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMask.lean#L37-L52)

### 4. Exact domination and independent domination of rectangles

[English article, p. 9](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=9)


For all full coarse rectangles $w,h\ge3$,


$$
\gamma=i=\begin{cases}2wh+1,& |w-h|\leq 1,\\2wh+2,&\text{otherwise}.\end{cases}
$$


Formal targets: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 5. Exact row-transfer algorithm for domination and minimum-set counting

[English article, p. 10](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=10)


For every finite coarse mask in a nonnegative $w$-by-$h$ box with $w\ge0$, $h>0$, the executable row transfer returns a pair (k,c), where k is the exact minimum and c is the number of minimizing original-graph subsets, for ordinary or independent mode. No frame or connectivity assumption is required. The returned minimum is attained, no feasible set is smaller, and the returned count is exactly the number of minimum subsets. This is an exact algorithm, not a universal closed-form expression or a polynomial-time claim for varying width.


Formal targets: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMaskTransfer.lean#L27-L52)

### 6. Unbounded additive domination gap at fixed width

[English article, p. 12](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=12)


For each $n\ge1$ there is a connected complete-frame mask $H_n$ of coarse width $11$ with

$$
\gamma(G(H_n))\le116n+46,\qquad
i(G(H_n))\ge117n+44-\lfloor n/2\rfloor.
$$

Consequently $i(G(H_n))-\gamma(G(H_n))\ge\lceil n/2\rceil-2$.


Formal targets: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionConnectedFrame.lean#L9-L16)

### 7. Exact minimum independent dominating-set counts in near-square rectangles

[English article, p. 14](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=14)


For a full $m$-by-$m$ rectangle, $m\ge3$, $c_i=8m-12$. For $m$-by-$(m+1)$, $m\ge3$, $c_i=4m-4$. Here $w,h$ are the two coarse dimensions, and the optimum size is $2wh+1$ by Theorem 4.


Formal targets: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionCount.lean#L14-L21), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 8. Stabilization of ordinary and independent minimum-set counts at coarse width three

[English article, p. 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


For a full $3$-by-$h$ rectangle,

| Mode | Domain | Minimum | Number of minimum subsets |
|---|---|---|---|
| Ordinary | $h\geq9$ | $6h+2$ | 7098 |
| Independent | $h\geq6$ | $6h+2$ | 1152 |


Formal targets: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripE.lean#L24-L28)

### 9. Exact stabilized minimum-set counts in narrow strips

[English article, p. 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


For full coarse strips the following stabilized counts are exact:

| Width | Mode | Domain | Minimum | Number of minimum subsets |
|---|---|---|---|---|
| 1 | Ordinary | $h\geq4$ | $2h+2$ | 98 |
| 1 | Independent | $h\geq4$ | $2h+2$ | 18 |
| 2 | Ordinary | $h\geq7$ | $4h+2$ | 992 |
| 2 | Independent | $h\geq5$ | $4h+2$ | 128 |
| 4 | Independent | $h\geq7$ | $8h+2$ | 4608 |


Formal targets: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG4.lean#L23-L26)

### 10. Exponential growth of ordinary minimum dominating-set counts at coarse width four

[English article, p. 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


For a full coarse rectangle of width four and every $h\ge8$, in ordinary mode, the number of minimum dominating subsets is at least $2^{\lfloor(h-8)/3\rfloor}$.


Formal targets: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 11. Exact domination and minimum dominating-set counts in the periodic perforated king strip

[English article, p. 17](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=17)


For every integer $h\ge1$,


$$
\gamma(K_h)=i(K_h)=h+1,\qquad c_o=c_i=\max(2,h),
$$

and every minimum dominating set is independent.


Formal targets: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionKing.lean#L18-L29)

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.tex)
- [article_source · ru](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf)
- [article · ru](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf)
- [Exact release](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3-manuscript-20261208)
- [Verification](https://timurautomation.github.io/mathematical-proofs/domination/#verification)

## References (original bibliography)

- OEIS Foundation Inc., The On-Line Encyclopedia of Integer Sequences, entry A291775 (including the conjecture and construction by A. Bickle). <https://oeis.org/A291775>
- D. Gonçalves, A. Pinlou, M. Rao and S. Thomassé, The Domination Number of Grids, SIAM Journal on Discrete Mathematics 25 (2011), 1443–1453. <https://doi.org/10.1137/11082574>
- S. Crevals and P. R. J. Östergård, Independent domination of grids, Discrete Mathematics 338 (2015), 1379–1384. <https://doi.org/10.1016/j.disc.2015.02.015>
- S. Mertens, Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph, Journal of Integer Sequences 27 (2024), Article 24.7.6. <https://cs.uwaterloo.ca/journals/JIS/VOL27/Mertens2/mertens12.html> <https://doi.org/10.48550/arXiv.2408.08053>
- S. Jahari and S. Alikhani, On the independent domination polynomial of a graph, Discrete Applied Mathematics 289 (2021), 416–426. <https://doi.org/10.1016/j.dam.2020.10.019>
- L. Shan, H. Li and Z. Zhang, Domination number and minimum dominating sets in pseudofractal scale-free web and Sierpiński graph, Theoretical Computer Science 677 (2017), 12–30. <https://doi.org/10.1016/j.tcs.2017.03.009> <https://arxiv.org/abs/1703.09023>
- S. Wang and B. Wei, A note on the independent domination number versus the domination number in bipartite graphs, Czechoslovak Mathematical Journal 67 (2017), 533–536. <https://doi.org/10.21136/CMJ.2017.0068-16>
- G. Brinkmann and S. Van Overberghe, Bounds for the ratio between the independent domination number and the domination number, preprint (2026). <https://doi.org/10.48550/arXiv.2606.16698> <https://arxiv.org/abs/2606.16698v2>
- J. A. Martínez, M. Mora, M. L. Puertas and J. Tejel, Domination in cylindrical graphs, Ars Mathematica Contemporanea 26 (2026), #P3.10. <https://doi.org/10.26493/1855-3974.3608.fc9>
