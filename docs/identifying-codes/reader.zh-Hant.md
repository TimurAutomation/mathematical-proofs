# 阿基米德網格中識別碼的精確密度與改進界

> 摘要與命題 · 1.0.0 · zh-Hant
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/identifying-codes/
> Source commit: 2f358e09c24d79ef5107532e25eb300a4276f45a
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/identifying-codes-archimedean/blob/2f358e09c24d79ef5107532e25eb300a4276f45a/README.md)

## 摘要

菱形三六邊形網格識別碼的精確密度 11/30，以及其他三個網格的改進下界。

完整論文僅提供英文版。翻譯概述不是全文翻譯。

## 結果

| 網格 | 下界 | 上界 |
|---|---:|---:|
| 菱形三六邊形 (3.4.6.4) | 11/30 | 11/30 |
| 扭稜正方形 | 3183418181817/10000000000000 | 9/28 |
| 截角三六邊形 (4.6.12) | 3560438128069/8276688000000 | 45/104 |
| 六邊形 | 41094989009/98155651209 | 53/126 |

在公開版本 1.0.0 中，另外三個密度區間仍未解決。上界來自所引文獻，本文貢獻在於下界。有限證書支持所述界限，並不意味著完整的 Lean 形式化或獨立同儕評審。

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/identifying-codes/paper.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/identifying-codes/paper.pdf)
- [Exact release](https://github.com/TimurAutomation/identifying-codes-archimedean/releases/tag/v1.0.0)
- [Verification](https://timurautomation.github.io/mathematical-proofs/zh-Hant/identifying-codes/#verification)

## References (original bibliography)

- R. Sampaio, Identifying codes of Archimedean grids, arXiv:2610.32192v4, 19 November 2026. <https://arxiv.org/abs/2610.32192v4>
- Y. Tsujimura, Density bounds for identifying codes in the hexagonal and truncated trihexagonal grids, preprint v2.0.0, 11 November 2026. <https://doi.org/10.5281/zenodo.24136377>
- V. Salo and I. Törmä, Finding codes on infinite grids automatically, Fundamenta Informaticae 191 (2024), nos. 3–4. <https://doi.org/10.3233/FI-242186>
- D. Stolee, Automated discharging arguments for density problems in grids, arXiv:1409.5922. <https://arxiv.org/abs/1409.5922>
- T. Inoue and Y. Nakamura, Ehrhart theory on periodic graphs, Algebraic Combinatorics 7 (2024), 969–1010. <https://doi.org/10.5802/alco.367>
