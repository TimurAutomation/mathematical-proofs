# 阿基米德网格中识别码的精确密度与改进界

> 摘要与命题 · 1.0.0 · zh-Hans
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/identifying-codes/
> Source commit: 2f358e09c24d79ef5107532e25eb300a4276f45a
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/identifying-codes-archimedean/blob/2f358e09c24d79ef5107532e25eb300a4276f45a/README.md)

## 摘要

菱形三六边形网格识别码的精确密度 11/30，以及另外三个网格的改进下界。

完整论文仅提供英文版。翻译概述不是全文翻译。

## 结果

| 网格 | 下界 | 上界 |
|---|---:|---:|
| 菱形三六边形 (3.4.6.4) | 11/30 | 11/30 |
| 扭棱正方形 | 3183418181817/10000000000000 | 9/28 |
| 截角三六边形 (4.6.12) | 3560438128069/8276688000000 | 45/104 |
| 六边形 | 41094989009/98155651209 | 53/126 |

在公开版本 1.0.0 中，另外三个密度区间仍未解决。上界来自所引文献，本文贡献在于下界。有限证书支持所述界限，并不意味着完整的 Lean 形式化或独立同行评审。

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/identifying-codes/paper.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/identifying-codes/paper.pdf)
- [Exact release](https://github.com/TimurAutomation/identifying-codes-archimedean/releases/tag/v1.0.0)
- [Verification](https://timurautomation.github.io/mathematical-proofs/zh-Hans/identifying-codes/#verification)

## References (original bibliography)

- R. Sampaio, Identifying codes of Archimedean grids, arXiv:2610.32192v4, 19 November 2026. <https://arxiv.org/abs/2610.32192v4>
- Y. Tsujimura, Density bounds for identifying codes in the hexagonal and truncated trihexagonal grids, preprint v2.0.0, 11 November 2026. <https://doi.org/10.5281/zenodo.24136377>
- V. Salo and I. Törmä, Finding codes on infinite grids automatically, Fundamenta Informaticae 191 (2024), nos. 3–4. <https://doi.org/10.3233/FI-242186>
- D. Stolee, Automated discharging arguments for density problems in grids, arXiv:1409.5922. <https://arxiv.org/abs/1409.5922>
- T. Inoue and Y. Nakamura, Ehrhart theory on periodic graphs, Algebraic Combinatorics 7 (2024), 969–1010. <https://doi.org/10.5802/alco.367>
