# Доминирование и подсчёт в перфорированных блочных решётках

> Аннотации и утверждения · v3 · ru
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/domination/
> Source commit: f2fd4612909b33a6b9c7dc2a5bb011b0df37e36e
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/f2fd4612909b33a6b9c7dc2a5bb011b0df37e36e/publication/readers/README.ru.md)

## Аннотация рукописи

Каждая занятая клетка конечной квадратной решётки заменяется восьмивершинным циклом; соседние блоки соединяются тремя рёбрами. Пусть $B$ — число блоков, а $\gamma,i$ — числа обычного и независимого доминирования. Для полных прямоугольников $w$ на $h$, $w,h\ge3$, оба числа равны $2wh+1$ при $|w-h|\le1$ и $2wh+2$ в остальных случаях. Для полных рамок с ровно одним истоком и одним стоком в каждом диагональном направлении найден ступенчатый критерий равенства $2B+1$. Построено связное семейство полных рамок ширины 11 (без условия единственности), в котором $i-\gamma\ge\lceil n/2\rceil-2$ при каждом $n\ge1$. Точная рекурсия по строкам вычисляет оба минимума и число достигающих их множеств для произвольных конечных масок.

Для полных квадратов $m$ на $m$ и прямоугольников $m$ на $m+1$, $m\ge3$, число наименьших независимых доминирующих множеств равно соответственно $8m-12$ и $4m-4$. В ряде узких полос числа оптимальных множеств стабилизируются; при ширине четыре число обычных наименьших множеств не меньше $2^{\lfloor(h-8)/3\rfloor}$ при $h\ge8$. Отдельно рассмотрена перфорированная полоса графа ходов короля из трёх столбцов высотой $3h$: $\gamma=i=h+1$, в каждом режиме имеется ровно $\max(2,h)$ наименьших множеств, $h\ge1$. В доказательствах структурные рассуждения сочетаются с точными конечными вычислениями.

## Навигатор по утверждениям

**Ключевые слова:** число доминирования; независимое доминирование; перфорированные блочные решётки; наименьшие доминирующие множества; матрицы переноса.




Определения: $B=|H|$ — число укрупнённых клеток. Полная рамка содержит всю границу прямоугольника при $w,h\ge3$; полный прямоугольник содержит все его клетки. Наименьшее множество имеет наименьшую мощность среди всех допустимых, а не только минимально по включению. Обычное доминирование использует замкнутые окрестности и не требует независимости; в независимом режиме выбранные вершины попарно несмежны. Считаются различные подмножества, а не классы симметрии. В одном диагональном направлении исток не имеет западного и северного соседей, сток — восточного и южного; другое направление получается отражением. В полосе графа ходов короля смежность определяется расстоянием Чебышёва, а не манхэттенским расстоянием: три столбца, в каждой тройке строк удалена центральная вершина среднего столбца. Предельное покрытие имеет мощность $2B+1$. Нижняя оценка не означает точного значения. Полная статья определяет опоры ступенчатого пути и конечные вычислительные предпосылки. Символы $\gamma,i$ обозначают два минимума, а $c_o,c_i$ — соответствующие числа достигающих их подмножеств. В полосе графа ходов короля нет рёбер, замыкающих противоположные границы. Здесь $H$ — конечное множество занятых укрупнённых клеток, а порт — середина стороны восьмивершинного блока. Числа $s,t$ — количества истоков и стоков; $s',t'$ — их количества после отражения одной координаты.

## Результаты

Утверждения соответствуют исходному v3. Обозначения и определения графов — в оригинальной статье; ссылки на проверенные формальные цели не означают, что каждая теорема целиком является одной такой целью.

### 1. Границы доминирования

[Русская статья, с. 7](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf#page=7) · [Английская статья, с. 6](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=6)


Для всякого конечного $H$ выполнено


$$
2B\leq\gamma(G(H))\leq i(G(H))\leq 2B+\min(s+t,s'+t').
$$



### 2. Границы для полных рамок

[Русская статья, с. 7](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf#page=7) · [Английская статья, с. 6](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=6)


Для полной рамки $\gamma\ge2B+1$. Если каждая пара противоположных крайних углов содержит заблокированный угол (отсутствует внутренний диагональный блок), то $\gamma\ge2B+2$. При этом условии заблокированных углов, если $\min(s+t,s'+t')=2$, то $\gamma=i=2B+2$.


Формальные цели: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionGeneral.lean#L21-L34), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionFrontier.lean#L17-L32), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionResidual.lean#L48-L66)

### 3. Ступенчатый критерий при единственных диагональных экстремумах

[Русская статья, с. 9](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf#page=9) · [Английская статья, с. 7](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=7)


Пусть полная рамка имеет ровно один исток и один сток в каждом диагональном направлении. Тогда $\gamma=i\in\{2B+1,2B+2\}$, причём $\gamma=i=2B+1$ тогда и только тогда, когда допустимо хотя бы одно из 4 нормализованных ступенчатых направлений.


Формальные цели: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMask.lean#L37-L52)

### 4. Точные числа доминирования прямоугольников

[Русская статья, с. 10](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf#page=10) · [Английская статья, с. 9](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=9)


Для всех полных укрупнённых прямоугольников $w,h\ge3$ выполнено


$$
\gamma=i=\begin{cases}2wh+1,& |w-h|\leq 1,\\2wh+2,&\text{иначе}.\end{cases}
$$


Формальные цели: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 5. Точный перенос по строкам и подсчёт

[Русская статья, с. 12](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf#page=12) · [Английская статья, с. 10](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=10)


Для каждой конечной укрупнённой маски в прямоугольнике $w$ на $h$ с неотрицательными координатами при $w\ge0$, $h>0$ исполнимый алгоритм переноса по строкам возвращает пару (k,c), где k — точный минимум, c — число минимизирующих подмножеств вершин исходного графа, в обычном или независимом режиме. Условия наличия рамки или связности не требуются. Возвращаемый минимум достигается, ни одно допустимое множество не меньше, а возвращаемое количество в точности равно числу наименьших множеств. Это точный алгоритм, а не универсальная формула в замкнутом виде и не утверждение о полиномиальном времени при переменной ширине.


Формальные цели: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMaskTransfer.lean#L27-L52)

### 6. Неограниченный аддитивный разрыв при фиксированной ширине

[Русская статья, с. 15](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf#page=15) · [Английская статья, с. 12](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=12)


Для каждого $n\ge1$ существует связная маска с полной рамкой $H_n$ укрупнённой ширины $11$, для которой


$$
\gamma(G(H_n))\le116n+46,\qquad
i(G(H_n))\ge117n+44-\lfloor n/2\rfloor.
$$


Следовательно, $i(G(H_n))-\gamma(G(H_n))\ge\lceil n/2\rceil-2$.


Формальные цели: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionConnectedFrame.lean#L9-L16)

### 7. Подсчёт наименьших независимых доминирующих множеств в почти квадратных прямоугольниках

[Русская статья, с. 17](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf#page=17) · [Английская статья, с. 14](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=14)


Для полного прямоугольника $m$ на $m$, $m\ge3$, выполнено $c_i=8m-12$. Для $m$ на $(m+1)$, $m\ge3$, выполнено $c_i=4m-4$. Здесь $w,h$ — два укрупнённых размера, а оптимальная мощность равна $2wh+1$ по теореме 4.


Формальные цели: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionCount.lean#L14-L21), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 8. Стабилизация при ширине три

[Русская статья, с. 19](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf#page=19) · [Английская статья, с. 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


Для полного прямоугольника $3$ на $h$:

| Режим | Область | Минимум | Количество наименьших множеств |
|---|---|---|---|
| Обычное | $h\geq9$ | $6h+2$ | 7098 |
| Независимое | $h\geq6$ | $6h+2$ | 1152 |


Формальные цели: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripE.lean#L24-L28)

### 9. Точные стабилизированные количества в узких полосах

[Русская статья, с. 19](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf#page=19) · [Английская статья, с. 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


Для полных укрупнённых полос следующие стабилизированные количества точны:

| Ширина | Режим | Область | Минимум | Количество наименьших множеств |
|---|---|---|---|---|
| 1 | Обычное | $h\geq4$ | $2h+2$ | 98 |
| 1 | Независимое | $h\geq4$ | $2h+2$ | 18 |
| 2 | Обычное | $h\geq7$ | $4h+2$ | 992 |
| 2 | Независимое | $h\geq5$ | $4h+2$ | 128 |
| 4 | Независимое | $h\geq7$ | $8h+2$ | 4608 |


Формальные цели: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG4.lean#L23-L26)

### 10. Экспоненциальный рост при ширине четыре

[Русская статья, с. 19](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf#page=19) · [Английская статья, с. 16](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=16)


Для полного укрупнённого прямоугольника ширины 4 и каждого $h\ge8$ число наименьших обычных доминирующих подмножеств не меньше $2^{\lfloor(h-8)/3\rfloor}$.


Формальные цели: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 11. Точные минимумы и количества в периодической полосе графа ходов короля

[Русская статья, с. 21](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf#page=21) · [Английская статья, с. 17](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf#page=17)


Для каждого целого $h\ge1$ выполнено


$$
\gamma(K_h)=i(K_h)=h+1,\qquad c_o=c_i=\max(2,h),
$$


и всякое наименьшее доминирующее множество независимо.


Формальные цели: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionKing.lean#L18-L29)

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.tex)
- [article_source · ru](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/domination/Article.en.pdf)
- [article · ru](https://timurautomation.github.io/mathematical-proofs/domination/Article.ru.pdf)
- [Exact release](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3-manuscript-20261208)
- [Verification](https://timurautomation.github.io/mathematical-proofs/ru/domination/#verification)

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
