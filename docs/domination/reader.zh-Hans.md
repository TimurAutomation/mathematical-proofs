# 穿孔块网格图的支配与计数

> 摘要与命题 · v3 · zh-Hans
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/domination/
> Source commit: f2fd4612909b33a6b9c7dc2a5bb011b0df37e36e
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/f2fd4612909b33a6b9c7dc2a5bb011b0df37e36e/publication/readers/README.zh-Hans.md)

## 摘要

将有限正方网格的每个占用单元替换为一个八顶点圈，相邻区块之间用三条边连接。设区块数为 $B$，普通支配数和独立支配数分别为 $\gamma,i$。对于 $w$ × $h$ 的完整矩形（$w,h\ge3$），当 $|w-h|\le1$ 时，两者均为 $2wh+1$，否则均为 $2wh+2$。对每个对角方向恰有一个源点和一个汇点的完整框架，给出等号 $2B+1$ 成立的阶梯路径判据。构造宽度固定为11的连通完整框架族（不要求唯一性），使得对任意 $n\ge1$ 均有 $i-\gamma\ge\lceil n/2\rceil-2$。精确的逐行转移递推可计算任意有限掩模的两个最小值及达到最小值的子集数。

对于完整的 $m$ × $m$ 和 $m$ × $(m+1)$ 矩形（$m\ge3$），最小独立支配集的数目分别为 $8m-12$ 和 $4m-4$。若干窄条带的计数趋于稳定；宽度为4时，普通最小支配集的数目在 $h\ge8$ 时至少为 $2^{\lfloor(h-8)/3\rfloor}$。另行考虑三列、高为 $3h$ 的穿孔国王图条带，其中 $\gamma=i=h+1$，两类达到最小值的支配集数目均恰为 $\max(2,h)$，$h\ge1$。证明结合结构论证与精确有限计算。

**关键词:** 支配数; 独立支配数; 穿孔块网格图; 最小支配集; 转移矩阵.



定义：$B=|H|$ 是粗网格单元数。完整框架包含 $w,h\ge3$ 的矩形的全部边界；完整矩形包含所有单元。最小集指所有可行集合中顶点数最少的集合，不是仅关于包含关系的极小集。普通支配使用闭邻域，不要求独立；独立支配还要求选中顶点互不相邻。计数对象是不同的子集，而非对称等价类。在一个对角方向，源点没有西、北邻居，汇点没有东、南邻居；另一方向通过反射得到。王图条带用切比雪夫距离定义邻接，而不是曼哈顿距离，共三列，每三行删去中间列中央顶点。下界不等于精确值。阶梯路径支撑条件及有限计算前提见全文。 $\gamma,i$ 表示两种最小值，$c_o,c_i$ 表示分别达到最小值的子集数。王图条带的相对边界不首尾相接。 这里 $H$ 为占用的粗网格单元构成的有限集合，端口是八顶点区块边的中点。$s,t$ 分别为源点和汇点的数量，$s',t'$ 为反射一个坐标后相应的数量。这里的紧支配集是指基数为 $2B+1$ 的支配集。

## 结果

命题对应原文 v3；符号及图的定义参见原文。形式化目标链接并不表示每个完整定理都恰好对应单个比较目标。

### 1. 支配与独立支配的界

[英文论文，第 6](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=6)


对任意有限 $H$，有


$$
2B\leq\gamma(G(H))\leq i(G(H))\leq 2B+\min(s+t,s'+t').
$$



### 2. 完整框架的支配数界

[英文论文，第 6](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=6)


对于完整框架，有 $\gamma\ge2B+1$。若每对相对的极端角中均有一个受阻角（向内的对角块缺失），则 $\gamma\ge2B+2$。在上述受阻角条件下，若 $\min(s+t,s'+t')=2$，则 $\gamma=i=2B+2$。


形式化目标: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionGeneral.lean#L21-L34), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionFrontier.lean#L17-L32), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionResidual.lean#L48-L66)

### 3. 对角极值唯一时的阶梯判据

[英文论文，第 7](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=7)


设完整框架在每个对角方向上恰有一个源点和一个汇点。则 $\gamma=i\in\{2B+1,2B+2\}$，且 $\gamma=i=2B+1$ 当且仅当 4 个归一化阶梯方向中至少一个是可行的。


形式化目标: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMask.lean#L37-L52)

### 4. 矩形的精确支配数

[英文论文，第 9](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=9)


对所有完整粗网格矩形 $w,h\ge3$，有


$$
\gamma=i=\begin{cases}2wh+1,& |w-h|\leq 1,\\2wh+2,&\text{否则}.\end{cases}
$$


形式化目标: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 5. 精确逐行转移与计数

[英文论文，第 10](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=10)


对于位于非负坐标的 $w$ 乘 $h$ 矩形内且满足 $w\ge0$、$h>0$ 的任意有限粗网格掩模，可执行的逐行转移算法返回一对 (k,c)，其中 k 是普通或独立支配模式下的精确最小值，c 是达到该最小值的原图顶点子集的数量。不需要框架或连通性的假设。返回的最小值可以达到，不存在更小的可行集合，返回的计数恰为最小集的数量。这是精确算法，而非普遍的闭式公式，也不声称宽度变化时具有多项式时间复杂度。


形式化目标: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMaskTransfer.lean#L27-L52)

### 6. 固定宽度下无界的加性差距

[英文论文，第 12](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=12)


对每个 $n\ge1$，存在连通完整框架掩模 $H_n$，其粗网格宽度为 $11$，使得


$$
\gamma(G(H_n))\le116n+46,\qquad
i(G(H_n))\ge117n+44-\lfloor n/2\rfloor.
$$


因此 $i(G(H_n))-\gamma(G(H_n))\ge\lceil n/2\rceil-2$。


形式化目标: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionConnectedFrame.lean#L9-L16)

### 7. 近正方形矩形的最小独立支配集计数

[英文论文，第 14](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=14)


对完整的 $m$ 乘 $m$ 矩形，$m\ge3$，有 $c_i=8m-12$。对 $m$ 乘 $(m+1)$ 的矩形，$m\ge3$，有 $c_i=4m-4$。这里 $w,h$ 是两个粗网格尺寸，由 定理4 得最优基数为 $2wh+1$。


形式化目标: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionCount.lean#L14-L21), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 8. 宽度三时的计数稳定性

[英文论文，第 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


对完整的 $3$ 乘 $h$ 矩形，

| 模式 | 适用范围 | 最小值 | 最小集数量 |
|---|---|---|---|
| 普通 | $h\geq9$ | $6h+2$ | 7098 |
| 独立 | $h\geq6$ | $6h+2$ | 1152 |


形式化目标: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripE.lean#L24-L28)

### 9. 窄条带的精确稳定计数

[英文论文，第 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


对于完整粗网格条带，下列稳定计数是精确的：

| 宽度 | 模式 | 适用范围 | 最小值 | 最小集数量 |
|---|---|---|---|---|
| 1 | 普通 | $h\geq4$ | $2h+2$ | 98 |
| 1 | 独立 | $h\geq4$ | $2h+2$ | 18 |
| 2 | 普通 | $h\geq7$ | $4h+2$ | 992 |
| 2 | 独立 | $h\geq5$ | $4h+2$ | 128 |
| 4 | 独立 | $h\geq7$ | $8h+2$ | 4608 |


形式化目标: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG4.lean#L23-L26)

### 10. 宽度四时的指数增长

[英文论文，第 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


对于粗网格宽度为 4 的完整矩形以及每个 $h\ge8$，普通最小支配子集的数量至少为 $2^{\lfloor(h-8)/3\rfloor}$。


形式化目标: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 11. 周期穿孔国王图条带的精确最小值和计数

[英文论文，第 17](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=17)


对每个整数 $h\ge1$，有


$$
\gamma(K_h)=i(K_h)=h+1,\qquad c_o=c_i=\max(2,h),
$$


且每个最小支配集均为独立集。


形式化目标: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionKing.lean#L18-L29)

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.tex)
- [article_source · ru](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf)
- [article · ru](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf)
- [Exact release](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3-manuscript-20261208)
- [Verification](https://timurautomation.github.io/mathematical-proofs/zh-Hans/domination/#verification)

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
