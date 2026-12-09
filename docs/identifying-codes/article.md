# Exact density and improved bounds for identifying codes in Archimedean grids

> Research summaries and statements · 1.0.0 · en
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/identifying-codes/
> Source commit: 2f358e09c24d79ef5107532e25eb300a4276f45a
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/identifying-codes-archimedean/blob/2f358e09c24d79ef5107532e25eb300a4276f45a/README.md)

## Manuscript abstract

We give a computer-assisted proof that the minimum density of a radius-one identifying code in the rhombitrihexagonal grid is $11/30$. The lower bound follows from an integer discharging certificate on adjacent triangle stars and matches a known periodic construction. We also obtain lower bounds $3183418181817/10^{13}$, $3560438128069/8276688000000$, and $41094989009/98155651209$ for the snub-square, truncated trihexagonal, and hexagonal grids, respectively. The certificates use finite local constraints, cancellation of overlap potentials, and verified obstructions to configurations of small surplus. We explain the passage from finite certificates to arbitrary codes on the infinite graphs, and identify limitations of two fixed-window discharging models.

## Statement guide

Exact identifying-code density 11/30 for the rhombitrihexagonal grid, with improved lower bounds for three other grids.

Only the English full article is available. The translated overview is not a full translation.

## Results

| Grid | Lower bound | Upper bound |
|---|---:|---:|
| Rhombitrihexagonal (3.4.6.4) | 11/30 | 11/30 |
| Snub-square | 3183418181817/10000000000000 | 9/28 |
| Truncated trihexagonal (4.6.12) | 3560438128069/8276688000000 | 45/104 |
| Hexagonal | 41094989009/98155651209 | 53/126 |

In public version 1.0.0, the other three density intervals are unresolved. Their upper bounds come from the cited literature; the contributions concern lower bounds. The supplied finite certificates support the claimed bounds, not a fully Lean-formalized or independently peer-reviewed result.

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/identifying-codes/paper.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/identifying-codes/paper.pdf)
- [Exact release](https://github.com/TimurAutomation/identifying-codes-archimedean/releases/tag/v1.0.0)
- [Verification](https://timurautomation.github.io/mathematical-proofs/identifying-codes/#verification)

## References (original bibliography)

- R. Sampaio, Identifying codes of Archimedean grids, arXiv:2610.32192v4, 19 November 2026. <https://arxiv.org/abs/2610.32192v4>
- Y. Tsujimura, Density bounds for identifying codes in the hexagonal and truncated trihexagonal grids, preprint v2.0.0, 11 November 2026. <https://doi.org/10.5281/zenodo.24136377>
- V. Salo and I. Törmä, Finding codes on infinite grids automatically, Fundamenta Informaticae 191 (2024), nos. 3–4. <https://doi.org/10.3233/FI-242186>
- D. Stolee, Automated discharging arguments for density problems in grids, arXiv:1409.5922. <https://arxiv.org/abs/1409.5922>
- T. Inoue and Y. Nakamura, Ehrhart theory on periodic graphs, Algebraic Combinatorics 7 (2024), 969–1010. <https://doi.org/10.5802/alco.367>
