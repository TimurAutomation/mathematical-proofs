# 三元素有限域上半幻方矩阵的置换矩阵分解支撑数的精确界

> 摘要与命题 · 1.0.3 · zh-Hans
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/myerson/
> Source commit: d5090e95d5479057b20c24ab39fd340489c92ac3
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/d5090e95d5479057b20c24ab39fd340489c92ac3/translations/README.zh-Hans.md)

## 摘要

设 $\beta(A)$ 为在三元素有限域 $F_3$ 上表示半幻方矩阵 A 所需的互不相同的置换矩阵的最少数目，其中各项系数均非零，且 A 的所有行和与列和具有同一个值。

我们证明，对于每个整数 $n\ge6$，所有 n 阶此类矩阵的 $\beta(A)$ 的最大值 $\beta(n,3)$ 等于 $\lceil4n/3\rceil$。

显式的极值矩阵给出下界。

为得到上界，我们将带符号的置换矩阵列表转换为整数提升，再转换为具有整数容量的二分图因子。

保持类别的舍入处理基本情形；在其他情形中，存在亏缺的割对重复行施加约束，并引导另一种带符号的构造。

随附的数学补充材料证明了余下的割可行性情形，包括对例外小子集的有界算术验证。

我们还得到 Myerson 的上界 $\beta(A)\le\lceil 3n/2\rceil$，适用于每个正整数阶数。

**关键词:** 半幻方矩阵; 置换矩阵分解; 有限域; 模3; 稀疏线性组合; Myerson问题.



以下 M(n)=β(n,3)。线表示行或列。带符号列表计算置换矩阵的正负号出现项。引理5–6的预算为非负整数，P−Q ≡ s (mod 3)，s 为公共和。选择为二值，且在 A 的零单元格上为零（舍入论证中为分数选择）；dℓ 为线 ℓ 上的选择数，yℓ 为其中余数为二的选择数。每个修补剖面 U,V 的行总量与列总量相等。令 μ(0)=0, μ(1)=2, μ(2)=1，tℓ=(线 ℓ 上 μ(Aᵢⱼ) 的和 + P−Q)/3。引理6要求所列标记行、剩余选择度及列容量条件。 除非另有说明，A 是三元素有限域 F₃ 上的半幻方矩阵。置换 σ 的置换矩阵 Pσ 在位置 (i,σ(i)) 取一，其余位置取零。P 与 Q 分别表示正号项和负号项的出现次数。

## 结果

### 1. 定理 — 三元素有限域上的最大支撑数的精确值

[论文页码 1](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=1)

对每个整数 $n\ge6$，


$$
M(n)=\beta(n,3)=\left\lceil \frac{4n}{3}\right\rceil.
$$

[`Myerson.exact_support`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactSupportSolutionDev.lean#L6) — Comparator 独立验证的确切目标定理（已接受的证明导出）。

### 2. 引理 — 带符号表示

[论文页码 2](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=2)

对非负整数 $P,Q$，存在恰含 $P$ 个正号置换矩阵出现项与 $Q$ 个负号置换矩阵出现项的表示，当且仅当存在非负整数矩阵 $p,q$，其各自的行和与列和为常数整数 $P,Q$，且满足 $p-q\equiv A\pmod3$。带符号列表的最小长度等于 $\beta(A)$。

[`signed_lift_iff`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L548) · [`signed_to_field_support`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L1876) — 整数提升及从带符号列表到域上支撑的转换（反向转换见正文）。

### 3. 引理 — 按类别舍入

[论文页码 3](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=3)

设 $x_{ij}\in[0,1]$ 为有理数，其行和与列和均为整数，且每个单元格属于有限个类别之一。存在具有相同行和与列和的二值矩阵 $X$，使每行、每列中的每个类别小计等于对应分数小计的向下取整或向上取整值。取值为 $x_{ij}=0$ 或 $1$ 的单元格保持该值不变。

[`category_round`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L852) — 属于已接受解答导出的声明；不一定是单独的验证目标

### 4. 引理 — 公共和为零

[论文页码 4](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=4)

若公共和为零，则 $\beta(A)\le2\left\lceil 2n/3\right\rceil$。

[`zero_lift`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L440) — 属于已接受解答导出的声明；不一定是单独的验证目标

### 5. 引理 — 精确修补剖面

[论文页码 4](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=4)

长度分别为 $P,Q$ 的带符号列表存在，当且仅当存在前述选择及非负整数行列修补剖面 $U,V$，每个剖面的行总量与列总量分别相等，并满足


$$
d_\ell=t_\ell+V_\ell-U_\ell,\qquad
 y_\ell\le P-t_\ell-2U_\ell-V_\ell .\tag{1}
$$

[`exact_profile_iff_signed`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L2106) — 相关源代码；不是已接受解答导出中的声明

### 6. 引理 — 重复行补全

[论文页码 5](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=5)

设 $h>0$ 行具有相同的无零元素字，在列集合 $C$ 上取二，在其补集上取一。固定平衡的整数修补剖面，使这 $h$ 行上的修补量为零。设标记行（其余行）具有满足各自行约束的分数选择，令 $D_j$ 为从 (1) 中所需列选择度减去这些贡献后剩余的列选择度。若 $0\le D_j\le h$，标记选择与剩余的余数二负载满足列容量上界，且


$$
\sum_{j\in C}D_j\le h(P-t_R),
$$


其中 $t_R$ 为重复行的共同目标值，则存在满足指定预算的带符号表示。

[`complete_scaled`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/UniformCompletionDev.lean#L112) — 公共和为一时的缩放补全；正文给出一般有理数版本。

### 7. 命题 — 达到精确下界的例子

[论文页码 5](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=5)

对每个 $n\ge6$，存在满足 $\beta(A)\ge\left\lceil 4n/3\right\rceil$ 的半幻方矩阵。

[`field_lower`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L7546) · [`lower_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L768) — 域上的下界及带符号列表的见证。

### 8. 引理 — 两个匹配

[论文页码 7](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=7)

设 $n\ge4$ 且公共和为一。存在置换 $\sigma,\tau$，使整数矩阵 $W=P_\sigma+P_\tau$ 在余数为二的单元格上满足 $W_{ij}\le1$。若零单元格上 $W_{ij}>0$，则该单元格所在的行和列都另有一个零。

[`allowed_matching`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L7116) · [`second_matching`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L47) — 分别为第一次和第二次匹配。

### 9. 命题 — 余数类一的上界

[论文页码 7](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=7)

若 $n=3m+1$ 且 $m\ge2$，则每个半幻方矩阵 $A$ 均满足 $\beta(A)\le4m+2$。

[`modOne_within`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L467) · [`sharp_modOne`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L502) — 完整的带符号上界及域上的结果。

### 10. 引理 — 阶数 3m+2

[论文页码 8](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=8)

对 $m\ge2$，每个 $3m+2$ 阶半幻方矩阵均有长度至多为 $4m+3$ 的带符号列表。

[`sharp_modTwo`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L511) · [`sharp_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/FinalDev.lean#L772) — 域上的完整上界；由引理2转换为带符号列表。

### 11. 引理 — 阶数为三的倍数且公共和为一

[论文页码 9](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=9)

对 $m\ge2$，每个公共和为一的 $3m$ 阶矩阵均具有长度至多为 $4m$ 的带符号表示。

[`global_sharp`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactGlobalDev.lean#L61) · [`backward_one_complete`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactGlobalDev.lean#L56) · [`signed_or_directional_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/SmallDirectionalDev.lean#L94) — 完整的全局结果、最后的反向情形和初始归约；由引理2将域上的上界转换为带符号列表。

### 12. 推论 — 所有正整数阶数的 Myerson 上界

[论文页码 11](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=11)

对每个正整数 $n$ 和每个半幻方矩阵 $A$（阶数 $n$，定义于域 $\mathbb{F}_3$ 上），均有 $\beta(A)\le\left\lceil 3n/2\right\rceil$。

[`myerson_upper`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L1921) — 相关源代码；不是已接受解答导出中的声明

本研究在 GPT-6.2 的大量协助下完成。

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
- [Verification](https://timurautomation.github.io/mathematical-proofs/zh-Hans/myerson/#verification)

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
