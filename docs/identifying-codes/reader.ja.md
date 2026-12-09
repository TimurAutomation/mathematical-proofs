# アルキメデス格子の識別符号に対する正確な密度と改善された評価

> 概要と命題 · 1.0.0 · ja
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/identifying-codes/
> Source commit: 2f358e09c24d79ef5107532e25eb300a4276f45a
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/identifying-codes-archimedean/blob/2f358e09c24d79ef5107532e25eb300a4276f45a/README.md)

## 概要

菱形三六角形格子の識別符号の正確な密度 11/30 と、他の三格子の下界の改善。

論文全文は英語のみです。翻訳された概要は全文の翻訳ではありません。

## 結果

| 格子 | 下界 | 上界 |
|---|---:|---:|
| 菱形三六角形 (3.4.6.4) | 11/30 | 11/30 |
| 変形正方形 | 3183418181817/10000000000000 | 9/28 |
| 切頂三六角形 (4.6.12) | 3560438128069/8276688000000 | 45/104 |
| 六角形 | 41094989009/98155651209 | 53/126 |

公開版 1.0.0 では、他の三つの密度区間は未解決です。上界は引用文献に基づき、研究の貢献は下界です。有限証明書は主張された評価を裏付けますが、Lean による完全な形式化や独立した査読を意味しません。

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/identifying-codes/paper.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/identifying-codes/paper.pdf)
- [Exact release](https://github.com/TimurAutomation/identifying-codes-archimedean/releases/tag/v1.0.0)
- [Verification](https://timurautomation.github.io/mathematical-proofs/ja/identifying-codes/#verification)

## References (original bibliography)

- R. Sampaio, Identifying codes of Archimedean grids, arXiv:2610.32192v4, 19 November 2026. <https://arxiv.org/abs/2610.32192v4>
- Y. Tsujimura, Density bounds for identifying codes in the hexagonal and truncated trihexagonal grids, preprint v2.0.0, 11 November 2026. <https://doi.org/10.5281/zenodo.24136377>
- V. Salo and I. Törmä, Finding codes on infinite grids automatically, Fundamenta Informaticae 191 (2024), nos. 3–4. <https://doi.org/10.3233/FI-242186>
- D. Stolee, Automated discharging arguments for density problems in grids, arXiv:1409.5922. <https://arxiv.org/abs/1409.5922>
- T. Inoue and Y. Nakamura, Ehrhart theory on periodic graphs, Algebraic Combinatorics 7 (2024), 969–1010. <https://doi.org/10.5802/alco.367>
