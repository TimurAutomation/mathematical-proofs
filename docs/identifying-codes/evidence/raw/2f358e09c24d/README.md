# Identifying codes in Archimedean grids

Research preprint by **Timur Bakhodirkhodzhaev**, 29 November 2026. [Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduce the certificates](supplement/README.md).

This work investigates the minimum density of radius-one identifying codes in four infinite Archimedean grids. The manuscript gives a computer-assisted matching lower bound for the rhombitrihexagonal grid and strengthened lower bounds for the other three.

| Grid | Lower bound | Upper bound |
|---|---:|---:|
| Rhombitrihexagonal (3.4.6.4) | 11/30 | 11/30 |
| Snub-square | 3183418181817/10000000000000 | 9/28 |
| Truncated trihexagonal (4.6.12) | 3560438128069/8276688000000 | 45/104 |
| Hexagonal | 41094989009/98155651209 | 53/126 |

The three unequal intervals remain open. The upper bounds are from the cited literature; the contributions concern lower bounds. The results are a preprint, not a peer-reviewed or fully Lean-formalized result.

## Verification

The supplementary manifest identifies the finite certificates and their exact input hashes. All 23 checks passed on Windows in isolated temporary directories. See the [supplement instructions](supplement/README.md) for Python, NumPy, Rust and the cited external archive. No optimization solver is needed for the main certificate replay.

## Sources

- Rudini Sampaio, [Identifying codes of Archimedean grids](https://arxiv.org/abs/2610.32192v4), arXiv:2610.32192v4 (2026). The original open intervals and known upper bounds.
- Yasuhito Tsujimura, [Density bounds for identifying codes in the hexagonal and truncated trihexagonal grids](https://doi.org/10.5281/zenodo.24136377), version 2.0.0 (2026). Stronger comparison bounds and the hexagonal charge tables; the external verification archive is not redistributed here.
- Ville Salo and Ilkka Törmä, [Finding codes on infinite grids automatically](https://doi.org/10.3233/FI-242186). Hexagonal upper bound 53/126 and finite-state methodology.

## Research process and limitations

The research was commissioned and directed by the named author. OpenAI ChatGPT was used extensively to develop mathematical arguments, implement and run computational experiments and verification programs, and draft and revise the manuscript. The published claims are supported by the supplied computational certificates and mathematical arguments; the replay results are not independent human peer review. Corrections and reproducibility reports are welcome in Issues.

## Licensing and citation

Original verification software: [MIT](LICENSE). Original manuscript and certificate data: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Third-party material is subject to its original rights; see [NOTICE.md](NOTICE.md). Cite the preprint using [CITATION.cff](CITATION.cff).
