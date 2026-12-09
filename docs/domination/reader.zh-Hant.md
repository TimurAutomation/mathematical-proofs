# 穿孔區塊網格圖的支配與計數

> 摘要與命題 · v3 · zh-Hant
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/domination/
> Source commit: f2fd4612909b33a6b9c7dc2a5bb011b0df37e36e
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/f2fd4612909b33a6b9c7dc2a5bb011b0df37e36e/publication/readers/README.zh-Hant.md)

## 摘要

將有限正方網格的每個佔用單元替換為一個八頂點環，相鄰區塊之間以三條邊連接。設區塊數為 $B$，普通支配數與獨立支配數分別為 $\gamma,i$。對於 $w$ × $h$ 的完整矩形（$w,h\ge3$），當 $|w-h|\le1$ 時，兩者均為 $2wh+1$，否則均為 $2wh+2$。對每個對角方向恰有一個源點及一個匯點的完整框架，給出等號 $2B+1$ 成立的階梯路徑判準。構造寬度固定為11的連通完整框架族（不要求唯一性），使得對任意 $n\ge1$ 均有 $i-\gamma\ge\lceil n/2\rceil-2$。精確逐行轉移遞迴可計算任意有限遮罩的兩個最小值與達到最小值的子集數。

對於完整的 $m$ × $m$ 及 $m$ × $(m+1)$ 矩形（$m\ge3$），最小獨立支配集的數目分別為 $8m-12$ 和 $4m-4$。若干窄條帶的計數趨於穩定；寬度為4時，普通最小支配集的數目在 $h\ge8$ 時至少為 $2^{\lfloor(h-8)/3\rfloor}$。另行考慮三欄、高為 $3h$ 的穿孔國王圖條帶，其中 $\gamma=i=h+1$，兩類達到最小值的支配集數目均恰為 $\max(2,h)$，$h\ge1$。證明結合結構論證與精確有限計算。

**關鍵詞:** 支配數; 獨立支配數; 穿孔區塊網格圖; 最小支配集; 轉移矩陣.



定義：$B=|H|$ 是粗網格單元數。完整框架包含 $w,h\ge3$ 的矩形的全部邊界；完整矩形包含所有單元。最小集指所有可行集合中頂點數最少的集合，不是僅關於包含關係的極小集。普通支配使用閉鄰域，不要求獨立；獨立支配還要求選中頂點互不相鄰。計數對象是不同的子集，而非對稱等價類。在一個對角方向，源點沒有西、北鄰居，匯點沒有東、南鄰居；另一方向透過反射得到。王圖條帶用切比雪夫距離定義鄰接，而不是曼哈頓距離，共三欄，每三行刪去中間欄中央頂點。下界不等於精確值。階梯路徑支撐條件及有限計算前提見全文。 $\gamma,i$ 表示兩種最小值，$c_o,c_i$ 表示分別達到最小值的子集數。王圖條帶的相對邊界不首尾相接。 這裡 $H$ 為佔用的粗網格單元所構成的有限集合，端口是八頂點區塊邊的中點。$s,t$ 分別為源點與匯點的數量，$s',t'$ 為反射一個座標後相應的數量。這裡的緊支配集指基數為 $2B+1$ 的支配集。

## 結果

命題對應原文 v3；符號及圖的定義參見原文。形式化目標連結並不表示每個完整定理都恰好對應單個比較目標。

### 1. 支配與獨立支配的界

[英文論文，第 6](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=6)


對任意有限 $H$，有


$$
2B\leq\gamma(G(H))\leq i(G(H))\leq 2B+\min(s+t,s'+t').
$$



### 2. 完整框架的支配數界

[英文論文，第 6](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=6)


對於完整框架，有 $\gamma\ge2B+1$。若每對相對的極端角中均有一個受阻角（向內的對角區塊缺失），則 $\gamma\ge2B+2$。在上述受阻角條件下，若 $\min(s+t,s'+t')=2$，則 $\gamma=i=2B+2$。


形式化目標: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionGeneral.lean#L21-L34), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionFrontier.lean#L17-L32), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionResidual.lean#L48-L66)

### 3. 對角極值唯一時的階梯判準

[英文論文，第 7](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=7)


設完整框架在每個對角方向上恰有一個源點和一個匯點。則 $\gamma=i\in\{2B+1,2B+2\}$，且 $\gamma=i=2B+1$ 若且唯若 4 個正規化階梯方向中至少一個是可行的。


形式化目標: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMask.lean#L37-L52)

### 4. 矩形的精確支配數

[英文論文，第 9](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=9)


對所有完整粗網格矩形 $w,h\ge3$，有


$$
\gamma=i=\begin{cases}2wh+1,& |w-h|\leq 1,\\2wh+2,&\text{否則}.\end{cases}
$$


形式化目標: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 5. 精確逐行轉移與計數

[英文論文，第 10](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=10)


對於位於非負座標的 $w$ 乘 $h$ 矩形內且滿足 $w\ge0$、$h>0$ 的任意有限粗網格遮罩，可執行的逐行轉移演算法傳回一對 (k,c)，其中 k 是普通或獨立支配模式下的精確最小值，c 是達到該最小值的原圖頂點子集數量。不需要框架或連通性的假設。傳回的最小值可以達到，不存在更小的可行集合，傳回的計數恰為最小集數量。這是精確演算法，而非普遍的閉式公式，亦不宣稱寬度變動時具有多項式時間複雜度。


形式化目標: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMaskTransfer.lean#L27-L52)

### 6. 固定寬度下無界的加性差距

[英文論文，第 12](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=12)


對每個 $n\ge1$，存在連通完整框架遮罩 $H_n$，其粗網格寬度為 $11$，使得


$$
\gamma(G(H_n))\le116n+46,\qquad
i(G(H_n))\ge117n+44-\lfloor n/2\rfloor.
$$


因此 $i(G(H_n))-\gamma(G(H_n))\ge\lceil n/2\rceil-2$。


形式化目標: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionConnectedFrame.lean#L9-L16)

### 7. 近正方形矩形的最小獨立支配集計數

[英文論文，第 14](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=14)


對完整的 $m$ 乘 $m$ 矩形，$m\ge3$，有 $c_i=8m-12$。對 $m$ 乘 $(m+1)$ 的矩形，$m\ge3$，有 $c_i=4m-4$。這裡 $w,h$ 是兩個粗網格尺寸，由 定理4 得最佳基數為 $2wh+1$。


形式化目標: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionCount.lean#L14-L21), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 8. 寬度三時的計數穩定性

[英文論文，第 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


對完整的 $3$ 乘 $h$ 矩形，

| 模式 | 適用範圍 | 最小值 | 最小集數量 |
|---|---|---|---|
| 普通 | $h\geq9$ | $6h+2$ | 7098 |
| 獨立 | $h\geq6$ | $6h+2$ | 1152 |


形式化目標: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripE.lean#L24-L28)

### 9. 窄帶區域的精確穩定計數

[英文論文，第 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


對於完整粗網格帶狀區域，下列穩定計數是精確的：

| 寬度 | 模式 | 適用範圍 | 最小值 | 最小集數量 |
|---|---|---|---|---|
| 1 | 普通 | $h\geq4$ | $2h+2$ | 98 |
| 1 | 獨立 | $h\geq4$ | $2h+2$ | 18 |
| 2 | 普通 | $h\geq7$ | $4h+2$ | 992 |
| 2 | 獨立 | $h\geq5$ | $4h+2$ | 128 |
| 4 | 獨立 | $h\geq7$ | $8h+2$ | 4608 |


形式化目標: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG4.lean#L23-L26)

### 10. 寬度四時的指數成長

[英文論文，第 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


對於粗網格寬度為 4 的完整矩形以及每個 $h\ge8$，普通最小支配子集的數量至少為 $2^{\lfloor(h-8)/3\rfloor}$。


形式化目標: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 11. 週期性穿孔國王圖帶狀區域的精確最小值與計數

[英文論文，第 17](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=17)


對每個整數 $h\ge1$，有


$$
\gamma(K_h)=i(K_h)=h+1,\qquad c_o=c_i=\max(2,h),
$$


且每個最小支配集均為獨立集。


形式化目標: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionKing.lean#L18-L29)

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.tex)
- [article_source · ru](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf)
- [article · ru](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf)
- [Exact release](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3-manuscript-20261208)
- [Verification](https://timurautomation.github.io/mathematical-proofs/zh-Hant/domination/#verification)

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
