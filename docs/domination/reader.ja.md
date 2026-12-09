# 穴あきブロック格子グラフの支配と数え上げ

> 概要と命題 · v3 · ja
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/domination/
> Source commit: f2fd4612909b33a6b9c7dc2a5bb011b0df37e36e
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/f2fd4612909b33a6b9c7dc2a5bb011b0df37e36e/publication/readers/README.ja.md)

## 概要

有限正方格子の各占有セルを8頂点の閉路で置き換え，隣接するブロックを3本の辺で結ぶ。ブロック数を $B$，通常の支配数と独立支配数をそれぞれ $\gamma,i$ とする。$w$ × $h$ の完全長方形（$w,h\ge3$）では，両者は $|w-h|\le1$ のとき $2wh+1$，それ以外のとき $2wh+2$ である。各対角方向で始点と終点がちょうど一つずつ存在する完全枠について，等号 $2B+1$ が成立するための階段状経路による判定条件を与える。一意性を仮定しない幅11の連結な完全枠の族を構成し，任意の $n\ge1$ に対して $i-\gamma\ge\lceil n/2\rceil-2$ を得る。厳密な行転送漸化式は任意の有限マスクについて両方の最小値とそれを達成する部分集合の個数を求める。

完全な $m$ × $m$ および $m$ × $(m+1)$ 長方形（$m\ge3$）の最小独立支配集合の個数はそれぞれ $8m-12$ と $4m-4$ である。いくつかの狭い帯では個数が安定し，幅4の通常支配では $h\ge8$ に対し個数は少なくとも $2^{\lfloor(h-8)/3\rfloor}$ である。別に，高さ $3h$ の3列の穴あきキンググラフの帯では $\gamma=i=h+1$ で，各モードの最小集合の個数はちょうど $\max(2,h)$ となる（$h\ge1$）。証明には構造的議論と厳密な有限計算を用いる。

**キーワード:** 支配数; 独立支配数; 穴あきブロック格子; 最小支配集合; 転送行列.



定義：$B=|H|$ は粗格子セルの数である。完全枠は $w,h\ge3$ の長方形の境界全体を含み、完全長方形はすべてのセルを含む。最小集合とは許容される全集合の中で要素数が最小の集合であり、包含関係に関する極小集合とは区別する。通常支配は閉近傍による支配で、独立性を要求しない。独立支配では選択した頂点同士が隣接しない。対称性による同値類ではなく、異なる部分集合を数える。一方の対角方向で始点は西と北の隣接セルを持たず、終点は東と南の隣接セルを持たない。他方の方向は反射で得る。キンググラフの帯ではマンハッタン距離でなくチェビシェフ距離による隣接を用い、3列の各3行の中央列中央の頂点を削除する。下界は厳密な値とは限らない。階段状経路の支持条件と有限計算の前提は論文本文を参照。 $\gamma,i$ は二つの最小値、$c_o,c_i$ はそれぞれを達成する部分集合の個数を表す。キンググラフの帯の両端は接続しない。 ここで $H$ は占有された粗格子セルの有限集合であり，ポートは8頂点ブロックの辺の中点である。$s,t$ は始点と終点の個数，$s',t'$ は一方の座標を反転した後の個数を表す。ここでいう厳密な被覆とは，要素数が $2B+1$ の支配集合である。

## 結果

命題は原論文 v3 に対応する。記号とグラフの定義は原論文を参照。形式化対象へのリンクは各定理全体が一つの比較対象であることを意味しない。

### 1. 支配数の上下界

[英語論文、p. 6](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=6)


任意の有限集合 $H$ に対して、


$$
2B\leq\gamma(G(H))\leq i(G(H))\leq 2B+\min(s+t,s'+t').
$$



### 2. 完全枠の支配数の境界

[英語論文、p. 6](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=6)


完全な枠について $\gamma\ge2B+1$ が成り立つ。向かい合う極端な角の各組に、内側の対角ブロックが欠けた角が含まれるならば $\gamma\ge2B+2$ が成り立つ。この角の条件のもとで $\min(s+t,s'+t')=2$ ならば $\gamma=i=2B+2$ が成り立つ。


形式化対象: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionGeneral.lean#L21-L34), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionFrontier.lean#L17-L32), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionResidual.lean#L48-L66)

### 3. 対角極値が一意な枠の階段状判定条件

[英語論文、p. 7](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=7)


完全な枠が各対角方向にちょうど一つの始点と終点を持つと仮定する。このとき $\gamma=i\in\{2B+1,2B+2\}$ が成り立ち、$\gamma=i=2B+1$ であることは、4 つの正規化された階段状方向のうち少なくとも一つが許容されることと同値である。


形式化対象: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMask.lean#L37-L52)

### 4. 長方形の厳密な支配数

[英語論文、p. 9](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=9)


すべての完全な粗格子長方形 $w,h\ge3$ について、


$$
\gamma=i=\begin{cases}2wh+1,& |w-h|\leq 1,\\2wh+2,&\text{その他}.\end{cases}
$$


形式化対象: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 5. 厳密な行転送法と数え上げ

[英語論文、p. 10](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=10)


非負座標の $w$ × $h$ の箱（$w\ge0$、$h>0$）内の任意の有限粗格子マスクについて、実行可能な行転送法は組 (k,c) を返す。k は通常または独立支配モードの厳密な最小要素数、c はその値を達成する元のグラフの頂点部分集合の個数である。枠や連結性の仮定は不要である。返された最小値は達成され、それより小さい実行可能集合は存在せず、個数は最小集合の個数と厳密に一致する。これは厳密なアルゴリズムであり、普遍的な閉形式の公式でも、幅が変わる場合の多項式時間の主張でもない。


形式化対象: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMaskTransfer.lean#L27-L52)

### 6. 固定幅で非有界な加法差

[英語論文、p. 12](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=12)


各 $n\ge1$ に対して、連結な完全枠マスク $H_n$（粗格子幅 $11$）が存在し、


$$
\gamma(G(H_n))\le116n+46,\qquad
i(G(H_n))\ge117n+44-\lfloor n/2\rfloor.
$$


従って $i(G(H_n))-\gamma(G(H_n))\ge\lceil n/2\rceil-2$ が成り立つ。


形式化対象: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionConnectedFrame.lean#L9-L16)

### 7. 正方形に近い長方形の最小独立支配集合の個数

[英語論文、p. 14](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=14)


完全な $m$ × $m$ 長方形で $m\ge3$ のとき、$c_i=8m-12$ である。$m$ × $(m+1)$ 長方形で $m\ge3$ のとき、$c_i=4m-4$ である。ここで $w,h$ は二つの粗格子寸法であり、定理4 により最適な要素数は $2wh+1$ である。


形式化対象: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionCount.lean#L14-L21), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 8. 幅3での個数の安定化

[英語論文、p. 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


完全な $3$ × $h$ 長方形について、

| モード | 適用範囲 | 最小値 | 最小集合の個数 |
|---|---|---|---|
| 通常 | $h\geq9$ | $6h+2$ | 7098 |
| 独立 | $h\geq6$ | $6h+2$ | 1152 |


形式化対象: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripE.lean#L24-L28)

### 9. 狭い帯の厳密な安定個数

[英語論文、p. 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


完全な粗格子帯について、以下の安定化した個数は厳密である。

| 幅 | モード | 適用範囲 | 最小値 | 最小集合の個数 |
|---|---|---|---|---|
| 1 | 通常 | $h\geq4$ | $2h+2$ | 98 |
| 1 | 独立 | $h\geq4$ | $2h+2$ | 18 |
| 2 | 通常 | $h\geq7$ | $4h+2$ | 992 |
| 2 | 独立 | $h\geq5$ | $4h+2$ | 128 |
| 4 | 独立 | $h\geq7$ | $8h+2$ | 4608 |


形式化対象: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG4.lean#L23-L26)

### 10. 幅4での指数的増加

[英語論文、p. 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


粗格子幅 4 の完全な長方形について、すべての $h\ge8$ で通常の最小支配部分集合の個数は少なくとも $2^{\lfloor(h-8)/3\rfloor}$ である。


形式化対象: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 11. 周期的穴あきキンググラフの最小値と個数

[英語論文、p. 17](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=17)


任意の整数 $h\ge1$ について、


$$
\gamma(K_h)=i(K_h)=h+1,\qquad c_o=c_i=\max(2,h),
$$


かつ、すべての最小支配集合は独立である。


形式化対象: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionKing.lean#L18-L29)

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.tex)
- [article_source · ru](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf)
- [article · ru](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf)
- [Exact release](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3-manuscript-20261208)
- [Verification](https://timurautomation.github.io/mathematical-proofs/ja/domination/#verification)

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
