# 3元体上の半魔方陣型行列の置換行列分解における支持数の鋭い評価

> 概要と命題 · 1.0.3 · ja
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/myerson/
> Source commit: d5090e95d5479057b20c24ab39fd340489c92ac3
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/d5090e95d5479057b20c24ab39fd340489c92ac3/translations/README.ja.md)

## 概要

$\beta(A)$ を、三元体 $F_3$ 上の半魔方陣型行列 A を表すのに必要な、非零係数を持つ相異なる置換行列の最小個数とする。A のすべての行和と列和は共通の値を持つ。

すべての整数 $n\ge6$ に対し、n 次のこのような行列について $\beta(A)$ の最大値 $\beta(n,3)$ が $\lceil4n/3\rceil$ に等しいことを証明する。

具体的な極値行列によって下界が得られる。

上界のために、符号付き置換行列の列を整数への持ち上げに変換し、さらに整数容量を持つ二部グラフの因子に変換する。

カテゴリー別の小計を床関数値または天井関数値に丸めることで基本的な場合を扱う。他の場合には、不足のあるカットが反復行を制約し、別の符号付き構成を導く。

付属の数学的補遺では、例外的な小部分集合に対する有限範囲の算術的検証を含め、残りのカットの許容性を証明する。

また、すべての正整数の次数について Myerson の上界 $\beta(A)\le\lceil 3n/2\rceil$ を得る。

**キーワード:** 半魔方陣型行列; 置換行列分解; 有限体; 3を法とする演算; 疎な線形結合; Myersonの問題.



以下で M(n)=β(n,3) とする。ラインは行または列である。符号付きリストは置換行列の正負の出現を数える。補題5–6では予算は非負整数で P−Q ≡ s (mod 3)、s は共通和とする。選択は二値で A の零セルでは零（丸めの議論では分数選択）、dℓ はライン ℓ の選択数、yℓ はそのうち剰余二のセル数である。各修復プロファイル U,V の行側と列側の総量は等しい。μ(0)=0, μ(1)=2, μ(2)=1 とし、tℓ=(ライン ℓ 上の μ(Aᵢⱼ) の和 + P−Q)/3 と定める。補題6は印付き行、残余次数、列容量についての明示された仮定を必要とする。 特に断らない限り A は F₃ 上の半魔方陣型行列である。置換 σ の置換行列 Pσ は位置 (i,σ(i)) の成分が 1、それ以外が 0 である。P と Q はそれぞれ正と負の出現回数を表す。

## 結果

### 1. 定理 — 三元体上の最大支持数の厳密値

[論文ページ 1](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=1)

すべての整数 $n\ge6$ に対して、


$$
M(n)=\beta(n,3)=\left\lceil \frac{4n}{3}\right\rceil.
$$

[`Myerson.exact_support`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactSupportSolutionDev.lean#L6) — Comparator による独立検証の対象となった正確な定理（受理済み証明エクスポート）。

### 2. 補題 — 符号付き表現

[論文ページ 2](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=2)

非負整数 $P,Q$ に対して、ちょうど $P$ 個の正の置換行列の出現と $Q$ 個の負の置換行列の出現による表現が存在するための必要十分条件は、非負整数行列 $p,q$ が存在し、それぞれのすべての行和・列和が一定の整数 $P,Q$ であり、かつ $p-q\equiv A\pmod3$ を満たすことである。符号付きリストの最小の長さは $\beta(A)$ に等しい。

[`signed_lift_iff`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L548) · [`signed_to_field_support`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L1876) — 整数リフトと符号付きリストから体上の台への変換（逆変換は本文）。

### 3. 補題 — カテゴリー別の丸め

[論文ページ 3](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=3)

$x_{ij}\in[0,1]$ が有理数であり、その行和と列和が整数で、各セルが有限個のカテゴリーのいずれかに属すると仮定する。同じ行和・列和を持つ二値行列 $X$ が存在し、各行・各列における各カテゴリーの小計は対応する分数の小計の床関数値または天井関数値である。$x_{ij}=0$ または $1$ のセルはその値を保つ。

[`category_round`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L852) — 受理済み解答エクスポートに含まれる宣言；必ずしも独立した検証対象ではない

### 4. 補題 — 共通和が零の場合

[論文ページ 4](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=4)

共通和が零ならば $\beta(A)\le2\left\lceil 2n/3\right\rceil$ が成り立つ。

[`zero_lift`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L440) — 受理済み解答エクスポートに含まれる宣言；必ずしも独立した検証対象ではない

### 5. 補題 — 厳密な修復プロファイル

[論文ページ 4](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=4)

長さ $P,Q$ の符号付きリストが存在するための必要十分条件は、前述の選択と非負整数の行・列修復プロファイル $U,V$ が存在し、それぞれの行側と列側の総量が等しく、次を満たすことである。


$$
d_\ell=t_\ell+V_\ell-U_\ell,\qquad
 y_\ell\le P-t_\ell-2U_\ell-V_\ell .\tag{1}
$$

[`exact_profile_iff_signed`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L2106) — 関連するソースのみ；受理済み解答エクスポートの宣言ではない

### 6. 補題 — 反復行の補完

[論文ページ 5](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=5)

$h>0$ 本の行が同一の零成分を持たない語を共有し、列の集合 $C$ 上で二、その補集合上で一であるとする。これら $h$ 本の行で修復量が零である、均衡した整数修復プロファイルを固定する。印を付けた（その他の）行がその行制約を満たす分数選択を持つとし、$D_j$ を (1) の必要な列次数からその寄与を差し引いた残りの列選択次数とする。$0\le D_j\le h$ であり、印付き行の選択と残りの剰余二の負荷が列の上限制約を満たし、さらに


$$
\sum_{j\in C}D_j\le h(P-t_R),
$$


（$t_R$ は反復行に共通の目標値）ならば、指定された予算で符号付き表現が存在する。

[`complete_scaled`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/UniformCompletionDev.lean#L112) — 共通和が1の場合のスケール付き補完；本文は一般の有理数版。

### 7. 命題 — 鋭い下界の達成例

[論文ページ 5](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=5)

すべての $n\ge6$ に対して $\beta(A)\ge\left\lceil 4n/3\right\rceil$ を満たす半魔方陣型行列が存在する。

[`field_lower`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L7546) · [`lower_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L768) — 体上の下界と符号付きリストの例。

### 8. 補題 — 二つのマッチング

[論文ページ 7](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=7)

$n\ge4$ で共通和が一であるとする。置換 $\sigma,\tau$ が存在し、整数行列としての $W=P_\sigma+P_\tau$ は剰余が二のセルで $W_{ij}\le1$ を満たす。零セルで $W_{ij}>0$ ならば、その行にも列にも別の零セルが存在する。

[`allowed_matching`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L7116) · [`second_matching`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L47) — 第1および第2のマッチング。

### 9. 命題 — 剰余類一の上界

[論文ページ 7](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=7)

$n=3m+1$ かつ $m\ge2$ ならば、すべての半魔方陣型行列 $A$ は $\beta(A)\le4m+2$ を満たす。

[`modOne_within`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L467) · [`sharp_modOne`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L502) — 符号付き上界全体と体上の結果。

### 10. 補題 — 次数 3m+2

[論文ページ 8](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=8)

$m\ge2$ に対し、次数 $3m+2$ のすべての半魔方陣型行列は長さが高々 $4m+3$ の符号付きリストを持つ。

[`sharp_modTwo`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L511) · [`sharp_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/FinalDev.lean#L772) — 体上の上界全体；補題2により符号付きリストに変換。

### 11. 補題 — 三の倍数の次数、共通和一

[論文ページ 9](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=9)

$m\ge2$ に対し、共通和が一で次数が $3m$ のすべての行列は長さが高々 $4m$ の符号付き表現を持つ。

[`global_sharp`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactGlobalDev.lean#L61) · [`backward_one_complete`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactGlobalDev.lean#L56) · [`signed_or_directional_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/SmallDirectionalDev.lean#L94) — 全体の結果、後向きの最終場合、初期の帰着；補題2により符号付きリストを得る。

### 12. 系 — すべての正の次数における Myerson の上界

[論文ページ 11](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=11)

すべての正整数 $n$ と、半魔方陣型行列 $A$（次数 $n$、体 $\mathbb{F}_3$ 上）に対し、$\beta(A)\le\left\lceil 3n/2\right\rceil$ が成り立つ。

[`myerson_upper`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L1921) — 関連するソースのみ；受理済み解答エクスポートの宣言ではない

本研究は GPT-6.2 の多大な支援を受けて実施された。

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.tex)
- [article_source · ru](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.tex)
- [supplement_source · en](https://timurautomation.github.io/mathematical-proofs/myerson/Supplement.en.tex)
- [supplement_source · ru](https://timurautomation.github.io/mathematical-proofs/myerson/Supplement.ru.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf)
- [article · ru](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf)
- [supplement · en](https://timurautomation.github.io/mathematical-proofs/myerson/Supplement.en.pdf)
- [supplement · ru](https://timurautomation.github.io/mathematical-proofs/myerson/Supplement.ru.pdf)
- [Exact release](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/tag/v1.0.3)
- [Verification](https://timurautomation.github.io/mathematical-proofs/ja/myerson/#verification)

## References (original bibliography)

- G. Myerson, third question in Open problems which might benefit from computational experiments, MathOverflow, 11 August 2025. <https://mathoverflow.net/a/499014>
- D. B. Leep and G. Myerson, Marriage, Magic, and Solitaire, American Mathematical Monthly 106 (1999), 419–429. <https://doi.org/10.2307/2589146>
- A. A. Sagle, A Relationship between Semi-Magic Squares and Permutation Matrices, American Mathematical Monthly 64 (1957), 658–659. <https://doi.org/10.2307/2309964>
- R. A. Brualdi and S. A. Meyer, A Gale–Berlekamp permutation-switching problem, European Journal of Combinatorics 44 (2015), 43–56. <https://doi.org/10.1016/j.ejc.2014.09.005>
- R. A. Brualdi and S. A. Meyer, Combinatorial properties of integer matrices and integer matrices mod k, Linear and Multilinear Algebra 66 (2018), 1380–1402. <https://doi.org/10.1080/03081087.2017.1356260>
- R. A. Brualdi and S. A. Meyer, Corrigendum: Combinatorial properties of integer matrices and integer matrices mod k, Linear and Multilinear Algebra 67 (2019), 647–648 (online 2 November 2018). <https://doi.org/10.1080/03081087.2018.1538314>
- A. E. Guterman, O. V. Markova and S. D. Sochnev, Algebra of semimagic matrices and its length, J. Math. Sci. (N. Y.) 199 (2014), 400–413; Russian original, Zap. Nauchn. Sem. POMI 419 (2013), 52–76. <https://doi.org/10.1007/s10958-014-1868-1>
- R. A. Brualdi and G. Dahl, Alternating sign matrices, extensions and related cones, Advances in Applied Mathematics 86 (2017), 19–49. <https://doi.org/10.1016/j.aam.2016.12.001>
- M. Öztürk, Permutation length of semimagic matrices modulo m, preprint, 6 December 2026. <https://github.com/MstfOztrk/semimagic-permutation-length/blob/a954850fea6d870bb708b9d26279303ad5613295/paper/semimagic-permutation-length-en.pdf>
