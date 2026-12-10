# Domination in Perforated and Recursive Graphs

> Research summaries and statements · v1.1 · en
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/recursive-perforated-graphs/
> Source commit: 06e0ea1477f7eef1bb0d47ef8469d54154e9faee
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/recursive-perforated-graphs/blob/06e0ea1477f7eef1bb0d47ef8469d54154e9faee/README.md)

## Manuscript abstract

We investigate the minimum cardinalities of dominating sets and independent dominating sets in two families of finite grid graphs. In the first family, each occupied cell of an arbitrary finite square-grid mask is replaced by an eight-vertex cycle, with adjacency inherited from the integer lattice. Fixing the selected corners reduces the remaining port choices to Boolean implications. If the forced closures are consistent and, in independent mode, the chosen corners are independent, the minimum extension has size $|C|+f+\nu(J)$, where $C$ is the corner set, $f$ counts forced selected ports and $\nu(J)$ is a maximum matching in a bipartite reachability graph. Minimizing over corner labels gives both domination numbers, with an exact criterion for their equality. This reduction does not require connectedness or bounded width.

For the finite Menger voxel graphs $G_n$, defined by ternary digit restrictions and face adjacency, we prove $\gamma(G_n)=i(G_n)=6$ for $n=1$ and $\gamma(G_n)=i(G_n)=4\cdot20^{n-1}+4$ for every $n\ge2$. The upper bound is attained by an independent parity construction; the unrestricted lower bound follows from a weighted neighborhood packing and a finite local verification valid at every level.

## Results

### 1. Fixed-corner matching in perforated grids

[Theorem 1 and proof](https://timurautomation.github.io/mathematical-proofs/recursive-perforated-graphs/Article.en.pdf#page=2) · [Formal proof](https://github.com/TimurAutomation/recursive-perforated-graphs/blob/06e0ea1477f7eef1bb0d47ef8469d54154e9faee/FinalHall.lean) · [Statement](https://github.com/TimurAutomation/recursive-perforated-graphs/blob/06e0ea1477f7eef1bb0d47ef8469d54154e9faee/ChallengeHall.lean) · [Finite controls](https://github.com/TimurAutomation/recursive-perforated-graphs/blob/06e0ea1477f7eef1bb0d47ef8469d54154e9faee/certificates/hall/junction-hall-independent.json).

For every finite coarse mask H of eight-point rings with Manhattan adjacency, and a feasible fixed corner label C, the exact cost of the best extension is |C| + f + ν(J), where f counts forced selected ports and ν(J) is a maximum matching in the bipartite free implication-reachability graph. Independent mode additionally requires independent junction choices and consistent forced closures. Minimizing over all labels yields both global domination numbers. The minimum gap is the minimum, over labels, of the ordinary excess above its optimum plus the independent penalty; equality holds exactly at an ordinary-optimal label with zero independent penalty. The remaining outer label optimization need not be polynomial. See the continuation of Section 2 for the exact all-integer budget equivalence and gap formula.

### 2. All-level Menger domination

[Theorem 2 and proof](https://timurautomation.github.io/mathematical-proofs/recursive-perforated-graphs/Article.en.pdf#page=3) · [Formal proof](https://github.com/TimurAutomation/recursive-perforated-graphs/blob/06e0ea1477f7eef1bb0d47ef8469d54154e9faee/SolutionMenger.lean) · [Statement](https://github.com/TimurAutomation/recursive-perforated-graphs/blob/06e0ea1477f7eef1bb0d47ef8469d54154e9faee/ChallengeMenger.lean) · [Weight certificate](https://github.com/TimurAutomation/recursive-perforated-graphs/blob/06e0ea1477f7eef1bb0d47ef8469d54154e9faee/certificates/menger/menger-exact-all-level.json).

For the discrete graph of retained ternary voxels with face adjacency, γ(G_n) = i(G_n) = 6 for n = 1, and γ(G_n) = i(G_n) = 4 × 20^(n−1) + 4 for every integer n ≥ 2. An explicit independent construction attains the unrestricted lower bound from a weighted packing certificate and the all-level local reduction. The formula is not inferred by extrapolation.

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/recursive-perforated-graphs/Article.en.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/recursive-perforated-graphs/Article.en.pdf)
- [Exact release](https://github.com/TimurAutomation/recursive-perforated-graphs/releases/tag/v1.1)
- [Verification](https://timurautomation.github.io/mathematical-proofs/recursive-perforated-graphs/#verification)

## References (original bibliography)

- P. Hall, On representatives of subsets, J. London Math. Soc. 10 (1935), 26–30. <https://doi.org/10.1112/jlms/s1-10.37.26>
- R. Diestel, Graph Theory, fifth ed., Springer, 2017, Section 2.1. <https://doi.org/10.1007/978-3-662-53622-3>
- T. Bakhodirkhodzhaev, Domination and Enumeration in Perforated Block Grids, v3, 2026. <https://doi.org/10.5281/zenodo.24794960>
- A. Bickle, Degrees of Menger and Sierpinski graphs, Congr. Numer. 227 (2016), 197–208. <https://combinatorialpress.com/cn/vol227/>
- E. W. Weisstein, Menger Sponge Graph, MathWorld. <https://mathworld.wolfram.com/MengerSpongeGraph.html>
- The On-Line Encyclopedia of Integer Sequences, A306244. <https://oeis.org/A306244>
