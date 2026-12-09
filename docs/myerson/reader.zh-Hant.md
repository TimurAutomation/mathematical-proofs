# 三元素有限體上半幻方矩陣的置換矩陣分解之支撐數的精確界

> 摘要與命題 · 1.0.3 · zh-Hant
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/myerson/
> Source commit: d5090e95d5479057b20c24ab39fd340489c92ac3
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/d5090e95d5479057b20c24ab39fd340489c92ac3/translations/README.zh-Hant.md)

## 摘要

設 $\beta(A)$ 為在三元素有限體 $F_3$ 上表示半幻方矩陣 A 所需的互不相同的置換矩陣的最少數目，其中各項係數均非零，且 A 的所有橫列和與直行和具有同一個值。

我們證明，對每個整數 $n\ge6$，所有 n 階此類矩陣的 $\beta(A)$ 的最大值 $\beta(n,3)$ 等於 $\lceil4n/3\rceil$。

顯式的極值矩陣給出下界。

為了得到上界，我們將帶符號的置換矩陣列表轉換為整數提升，再轉換為具有整數容量的二分圖因子。

保持類別的捨入處理基本情形；在其他情形中，存在虧缺的割對重複橫列施加限制，並引導另一種帶符號的構造。

隨附的數學補充資料證明其餘的割可行性情形，包括對例外小子集的有界算術驗證。

我們也得到 Myerson 的上界 $\beta(A)\le\lceil 3n/2\rceil$，適用於每個正整數階數。

**關鍵詞:** 半幻方矩陣; 置換矩陣分解; 有限體; 模3; 稀疏線性組合; Myerson問題.



以下 M(n)=β(n,3)。線表示橫列或直行。帶符號串列計算置換矩陣的正負號出現項。引理5–6的預算為非負整數，P−Q ≡ s (mod 3)，s 為共同和。選擇為二元，且在 A 的零儲存格上為零（捨入論證中為分數選擇）；dℓ 為線 ℓ 上的選擇數，yℓ 為其中餘數為二的選擇數。各修補剖面 U,V 的橫列總量與直行總量相等。令 μ(0)=0, μ(1)=2, μ(2)=1，tℓ=(線 ℓ 上 μ(Aᵢⱼ) 的和 + P−Q)/3。引理6要求所列標記橫列、剩餘選擇度及直行容量條件。 除非另有說明，A 是三元素有限體 F₃ 上的半幻方矩陣。置換 σ 的置換矩陣 Pσ 在位置 (i,σ(i)) 取一，其餘位置取零。P 與 Q 分別表示正號項和負號項的出現次數。

## 結果

### 1. 定理 — 三元素有限體上的最大支撐數之精確值

[論文頁碼 1](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=1)

對每個整數 $n\ge6$，


$$
M(n)=\beta(n,3)=\left\lceil \frac{4n}{3}\right\rceil.
$$

[`Myerson.exact_support`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactSupportSolutionDev.lean#L6) — Comparator 獨立驗證的確切目標定理（已接受的證明匯出）。

### 2. 引理 — 帶符號表示

[論文頁碼 2](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=2)

對非負整數 $P,Q$，存在恰含 $P$ 個正號置換矩陣出現項及 $Q$ 個負號置換矩陣出現項的表示，若且唯若存在非負整數矩陣 $p,q$，其各自的橫列和與直行和為常數整數 $P,Q$，且滿足 $p-q\equiv A\pmod3$。帶符號串列的最小長度等於 $\beta(A)$。

[`signed_lift_iff`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L548) · [`signed_to_field_support`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L1876) — 整數提升及從帶符號列表到域上支撐的轉換（反向轉換見正文）。

### 3. 引理 — 依類別捨入

[論文頁碼 3](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=3)

設 $x_{ij}\in[0,1]$ 為有理數，其橫列和與直行和均為整數，且每個儲存格屬於有限個類別之一。存在具有相同橫列和與直行和的二元矩陣 $X$，使每橫列、每直行中的各類別小計等於相應分數小計的下取整或上取整值。取值為 $x_{ij}=0$ 或 $1$ 的儲存格保持該值不變。

[`category_round`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L852) — 屬於已接受解答匯出的宣告；不一定是獨立驗證目標

### 4. 引理 — 共同和為零

[論文頁碼 4](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=4)

若共同和為零，則 $\beta(A)\le2\left\lceil 2n/3\right\rceil$。

[`zero_lift`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L440) — 屬於已接受解答匯出的宣告；不一定是獨立驗證目標

### 5. 引理 — 精確修補剖面

[論文頁碼 4](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=4)

長度分別為 $P,Q$ 的帶符號串列存在，若且唯若存在前述選擇以及非負整數的橫列與直行修補剖面 $U,V$，各剖面的橫列總量與直行總量分別相等，並滿足


$$
d_\ell=t_\ell+V_\ell-U_\ell,\qquad
 y_\ell\le P-t_\ell-2U_\ell-V_\ell .\tag{1}
$$

[`exact_profile_iff_signed`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L2106) — 相關原始碼；不是已接受解答匯出中的宣告

### 6. 引理 — 重複橫列的補全

[論文頁碼 5](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=5)

設 $h>0$ 個橫列具有相同且無零元素的字，在直行集合 $C$ 上取二，在其補集上取一。固定平衡的整數修補剖面，使這 $h$ 個橫列上的修補量為零。設標記橫列（其餘橫列）具有滿足各自橫列限制的分數選擇，令 $D_j$ 為從 (1) 中所需直行選擇度扣除這些貢獻後剩餘的直行選擇度。若 $0\le D_j\le h$，標記選擇與剩餘的餘數二負載符合直行容量上界，且


$$
\sum_{j\in C}D_j\le h(P-t_R),
$$


其中 $t_R$ 為重複橫列的共同目標值，則存在符合指定預算的帶符號表示。

[`complete_scaled`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/UniformCompletionDev.lean#L112) — 公共和為一時的縮放補全；正文給出一般有理數版本。

### 7. 命題 — 達到精確下界的例子

[論文頁碼 5](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=5)

對每個 $n\ge6$，存在滿足 $\beta(A)\ge\left\lceil 4n/3\right\rceil$ 的半幻方矩陣。

[`field_lower`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L7546) · [`lower_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L768) — 域上的下界及帶符號列表的見證。

### 8. 引理 — 兩個匹配

[論文頁碼 7](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=7)

設 $n\ge4$ 且共同和為一。存在置換 $\sigma,\tau$，使整數矩陣 $W=P_\sigma+P_\tau$ 在餘數為二的儲存格上滿足 $W_{ij}\le1$。若零儲存格上 $W_{ij}>0$，則該儲存格所在的橫列及直行都另有一個零。

[`allowed_matching`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L7116) · [`second_matching`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L47) — 分別為第一次和第二次匹配。

### 9. 命題 — 餘數類一的上界

[論文頁碼 7](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=7)

若 $n=3m+1$ 且 $m\ge2$，則每個半幻方矩陣 $A$ 均滿足 $\beta(A)\le4m+2$。

[`modOne_within`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L467) · [`sharp_modOne`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L502) — 完整的帶符號上界及域上的結果。

### 10. 引理 — 階數 3m+2

[論文頁碼 8](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=8)

對 $m\ge2$，每個 $3m+2$ 階半幻方矩陣均有長度至多為 $4m+3$ 的帶符號串列。

[`sharp_modTwo`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L511) · [`sharp_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/FinalDev.lean#L772) — 域上的完整上界；由引理2轉換為帶符號列表。

### 11. 引理 — 階數為三的倍數且共同和為一

[論文頁碼 9](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=9)

對 $m\ge2$，每個共同和為一的 $3m$ 階矩陣均具有長度至多為 $4m$ 的帶符號表示。

[`global_sharp`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactGlobalDev.lean#L61) · [`backward_one_complete`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactGlobalDev.lean#L56) · [`signed_or_directional_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/SmallDirectionalDev.lean#L94) — 完整的全局結果、最後的反向情形和初始歸約；由引理2將域上的上界轉換為帶符號列表。

### 12. 推論 — 所有正整數階數的 Myerson 上界

[論文頁碼 11](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=11)

對每個正整數 $n$ 和每個半幻方矩陣 $A$（階數 $n$，定義於體 $\mathbb{F}_3$ 上），均有 $\beta(A)\le\left\lceil 3n/2\right\rceil$。

[`myerson_upper`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L1921) — 相關原始碼；不是已接受解答匯出中的宣告

本研究在 GPT-6.2 的大量協助下完成。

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
- [Verification](https://timurautomation.github.io/mathematical-proofs/zh-Hant/myerson/#verification)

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
