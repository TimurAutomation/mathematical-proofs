# Exact Broadcast Densities and Integer-Demand Domination Bounds on Grid Graphs

> Research summaries and statements · v2 · en
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/
> Source commit: d7bb2d0a4897822bf5524d2a11b189bf678505b8
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/grid-domination-parameters/blob/d7bb2d0a4897822bf5524d2a11b189bf678505b8/README.md)

## Manuscript abstract

We study two local covering problems on grid graphs. For binary $(t,r)$ broadcasts on the truncated square tiling, we establish the unrestricted optimal densities $1/2$, $1/8$, $1/6$, and $1/16$ for parameter pairs $(2,2)$, $(3,1)$, $(3,2)$, and $(4,1)$, respectively. The lower bounds use square-cell obstructions, spatially cancelling corner inequalities, directed credits, and a capacitated Hall argument with four finite contradiction certificates. We also obtain an exact rectangular radius formula, clipped reception bounds, finite boundary transfers, and feasibility criteria for arbitrary positive strength and demand. Three previously proposed periodic constructions are verified explicitly. 

For integer-weight domination on Cartesian products of paths, a boundary-corrected rational packing strengthens a published fractional lower bound and yields strict improvement after rounding on sufficiently large rectangles. For each fixed rectangle we prove an eventually affine law in the integer demand along every optimal fractional denominator. The two graph models are distinct; their common theme is the use of local reception constraints and boundary geometry to control covering mass. The results are accompanied by formal proofs and exact finite certificates.

## Results

The first thirteen statements use the binary broadcast model on the truncated square tiling. The final two use nonnegative integer vertex weights on Cartesian products of paths. These are distinct covering models. Let N = 4mn + 2m + 2n and b = 2(m+n+2) in the first model. All claims below retain their exact graph and parameter hypotheses.

### 1. Exact port-graph distance

The distance between ports is given by the explicit signed-major-axis or alternating-axis formula, including the same-cell case. It applies to all vertices of the infinite port graph; the finite edge check is combined with an analytic reduction, not used as a radius sample.

[Read the lemma](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=3).

### 2. Isometric rectangular retraction

The induced rectangular octagonal-face graph is isometric in the infinite graph for every positive pair of dimensions. Coordinate clamping and outward-port reversal define an edge-preserving retraction, allowing finite and infinite distances to be compared.

[Read the lemma](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=3).

### 3. Exact rectangular radius

For 1 ≤ m ≤ n, A = ceil(n/2), B = ceil(m/2), the radius is 3A+B−(n mod 2) if A>B, and 4A plus the indicator that both dimensions are even otherwise. Transpose when m>n. A singleton broadcast exists exactly when t≥r+radius, for positive strength and demand.

[Read the theorem](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=3).

### 4. All-radius ball cardinality

The radius-s ball has B_s = floor((4s²+4s+5)/3) vertices for every nonnegative integer s. The result is derived from the exact port metric and the coordination sequence.

[Read the lemma](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=4).

### 5. Clipped reception bounds

For feasible positive parameters, the finite minimum is at least ceil(rN/K_G), which is at least ceil(rN/K). K is the exact clipped infinite capacity; it is attained as a finite maximum for sufficiently large rectangles. For t,r>1, the unrounded lower bound strictly improves the volume bound; integer strictness has the additional stated sufficient condition.

[Read the theorem](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=5).

### 6. Finite feasibility and tower removal

For positive t,r, a finite broadcast exists exactly when all vertices selected meet the demand. If no tower is individually removable, all N towers are necessary. Otherwise, a maximal separated subset of removable towers gives the upper bound N−ceil(|L|/M), with the capacity lower bound retained.

[Read the theorem](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=6).

### 7. Unrestricted infinite capacity

For positive t,r, the infinite graph is feasible exactly when r≤sum of B_s for s=0,…,t−1. Every feasible set has lower-limit density at least r/K, with no periodicity requirement. The volume lower bound for r=1 is exact at (2,1), with density 1/4.

[Read the theorem](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=6).

### 8. Verified periodic upper constructions

The three source-proposed periodic constructions at (4,2), (4,3), and (4,4) have verified densities 9/80, 1/7, and 1/6. These are attributed upper witnesses, not new exact optimum claims.

[Read the theorem](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=6).

### 9. Exact strength-two demand-two density

The unrestricted optimal density at (2,2) is 1/2. Every complete four-port cell requires at least two towers, and the opposite-port pattern attains the bound.

[Read the theorem](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=7).

### 10. Exact strength-three demand-one density

The unrestricted optimal density at (3,1) is 1/8. The integer corner-charge inequalities yield a global lower bound for every feasible set, and the attributed periodic pattern attains it.

[Read the theorem](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=7).

### 11. Exact strength-three demand-two density

The unrestricted optimal density at (3,2) is 1/6. Directed credits give a lower bound for all feasible sets, and the published period-six construction attains it.

[Read the theorem](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=8).

### 12. Exact strength-four demand-one density

The unrestricted optimal density at (4,1) is 1/16. The capacitated Hall proof uses four exact finite contradiction certificates and a boundary periodization argument for arbitrary infinite covers. The known periodic construction attains the lower bound.

[Read the theorem](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=9).

### 13. Finite rectangular upper bounds

For all m,n≥1, the upper bounds for (2,1), (3,1), (3,2), and (4,1) are respectively mn+m+n; min(floor((N+2b)/8),floor((m+1)(n+1)/2)); min(floor((N+2b)/6),mn+m+n); and min(floor((N+4b)/12),U(m,n),U(n,m)), where U(m,n)=(floor(n/2)+1)(ceil(m/2)+1). For mn>4 the (3,2) estimate is strictly smaller than mn+m+n. These are upper bounds, not general finite exact minima.

[Read the theorem](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=11).

### 14. Two-axis rational packing bound

For the Cartesian product of paths with m,n≥3 and integer demand q≥0, the optimum is at least ceil(qL(m,n)), with L the explicit rational packing in the article. Its real improvement over the stated Hare fractional baseline exceeds 42/275 when both dimensions are at least 11; the integer demand-two ceilings are strictly ordered when both are at least 15. No exact all-rectangle optimum is asserted.

[Read the theorem](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=12).

### 15. Eventual demand scaling

For each fixed Cartesian rectangle with m,n≥3, the fractional optimum is rational and attained. If an optimal fractional vector z has integral scaling dz and w=dρ, then the integer optimum at demand td equals tw for all nonnegative integer t; the optimum eventually increases by w after adding demand d. The threshold is existential and graph-dependent, not a uniform finite cutoff. General eventual quasi-polynomial behavior in parametric integer programming is known from [Shen (2018)](https://doi.org/10.1137/16M1102458); the direct argument here identifies an admissible period from any rational fractional optimum.

[Read the theorem](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf#page=14).

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.tex)
- [supplement_source · en](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Technical-Supplement.en.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Article.en.pdf)
- [supplement · en](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/Technical-Supplement.en.pdf)
- [Exact release](https://github.com/TimurAutomation/grid-domination-parameters/releases/tag/v2)
- [Verification](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/#verification)

## References (original bibliography)

- J. Cervantes and P. E. Harris, $(t,r)$ broadcast domination numbers and densities of the truncated square tiling graph, Research in the Mathematical Sciences 13, 36 (2026). <https://doi.org/10.1007/s40687-026-00623-0>
- T. Shlomi, Bounds on $(t,r)$ broadcast domination of $n$-dimensional grids, Discrete Mathematics & Theoretical Computer Science 24:1, no. 14 (published 2023). <https://doi.org/10.46298/dmtcs.5732>
- M. M. Carević, Domination Numbers on an Octagonal Chain and an Octagonal Grid, Ukrainian Mathematical Journal (2025), English translation. <https://doi.org/10.1007/s11253-025-02432-0>
- M. Naeem, M. K. Siddiqui, J. L. G. Guirao and W. Gao, New and Modified Eccentric Indices of Octagonal Grid $O^m_n$, Applied Mathematics and Nonlinear Sciences 3 (2018), 209–228. <https://doi.org/10.21042/AMNS.2018.1.00016>
- C. Goodman-Strauss and N. J. A. Sloane, A coloring-book approach to finding coordination sequences, Acta Crystallographica A 75 (2019), 121–134. <https://doi.org/10.1107/S2053273318014481>
- E. O. Hare, Fibonacci Numbers and Fractional Domination of $P_m× P_n$, The Fibonacci Quarterly 32 (1994), 69–73.; Journal copy. <https://doi.org/10.1080/00150517.1994.12429258> <https://www.fq.math.ca/Scanned/32-1/hare.pdf>
- J.-Y. Lee and C.-A. Liu, The integer ${2}$-domination number of grids (2025). arXiv:2502.00134v1. <https://arxiv.org/abs/2502.00134v1>
- F. Bonomo et al., Domination parameters with number 2: Interrelations and algorithmic consequences, Discrete Applied Mathematics 235 (2018), 23–50. <https://doi.org/10.1016/j.dam.2017.08.017>
- P. Hall, On Representatives of Subsets, Journal of the London Mathematical Society s1-10 (1935), 26–30. <https://doi.org/10.1112/jlms/s1-10.37.26>
- B. Shen, Parametrizing an Integer Linear Program by an Integer, SIAM Journal on Discrete Mathematics 32(1) (2018), 173–190. <https://doi.org/10.1137/16M1102458>
