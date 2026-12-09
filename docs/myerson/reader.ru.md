# Точная оценка числа перестановочных матриц в разложении полумагических матриц над полем из трёх элементов

> Аннотации и утверждения · 1.0.3 · ru
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/myerson/
> Source commit: d5090e95d5479057b20c24ab39fd340489c92ac3
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/d5090e95d5479057b20c24ab39fd340489c92ac3/translations/README.ru.md)

## Аннотация рукописи

У полумагической матрицы над полем из трёх элементов $\mathbb{F}_3$ суммы всех строк и столбцов равны одному и тому же элементу поля. Через $\beta(A)$ обозначим наименьшее число различных перестановочных матриц с ненулевыми коэффициентами, линейная комбинация которых равна $A$. Находим точное максимальное значение $\beta(n,3)$ по всем таким матрицам для каждого порядка $n\ge6$:


$$\beta(n,3)=\left\lceil\frac{4n}{3}\right\rceil.$$


Явно построенные экстремальные матрицы достигают этой границы. Верхняя оценка получается переходом к знаковым спискам перестановок и целочисленным подъёмам с последующим применением целочисленных потоков в двудольных сетях и округления по категориям. В исключительных случаях дефицитный разрез выделяет конфигурацию повторяющихся строк; изменение числа слагаемых каждого знака и распределение сбалансированных поправок позволяют построить допустимый фактор. В математическом приложении доказаны оставшиеся неравенства разрезов, включая исключительные конечные случаи. Результат улучшает прежнюю общую оценку $2n$ и отвечает на вопрос Мейерсона: $\beta(A)\le\lceil 3n/2\rceil$ для каждого положительного порядка.

## Навигатор по утверждениям

Пусть $\beta(A)$ — минимальное число различных перестановочных матриц с ненулевыми коэффициентами, необходимых для представления полумагической матрицы A над полем из трёх элементов $F_3$; суммы всех строк и всех столбцов A имеют одно общее значение.

Доказывается, что максимум $\beta(n,3)$ величины $\beta(A)$ по матрицам порядка n равен $\lceil4n/3\rceil$ для каждого целого $n\ge6$.

Явные экстремальные матрицы дают нижнюю оценку.

Для получения верхней оценки списки перестановочных матриц со знаками преобразуются в целочисленные подъёмы, а затем — в двудольные факторы с целочисленными пропускными способностями.

Округление с сохранением категорий охватывает элементарные случаи; в остальных случаях разрез с дефицитом ограничивает повторяющиеся строки и определяет альтернативную конструкцию со знаками.

В математическом приложении доказана допустимость оставшихся случаев разрезов, включая конечные арифметические проверки исключительных малых подмножеств.

Также получена оценка Мейерсона $\beta(A)\le\lceil 3n/2\rceil$ для каждого положительного целого порядка.

**Ключевые слова:** полумагические матрицы; разложение по перестановочным матрицам; конечные поля; арифметика по модулю 3; разреженные линейные комбинации; задача Мейерсона.



В формулировках M(n)=β(n,3). Линия — строка или столбец. Знаковые списки учитывают положительные и отрицательные вхождения перестановочных матриц. В леммах 5–6 числа вхождений — неотрицательные целые, P−Q ≡ s (mod 3), где s — общая сумма. Выбор бинарный и равен нулю на нулевых клетках A (дробный в аргументе округления); dℓ — число выбранных клеток линии ℓ, yℓ — число выбранных клеток с остатком два. Профили U,V каждый по отдельности имеют равные общие суммы по строкам и столбцам. Положим μ(0)=0, μ(1)=2, μ(2)=1 и tℓ=(сумма μ(Aᵢⱼ) на линии ℓ + P−Q)/3. Лемма 6 условна: требуются указанные ограничения помеченных строк, остаточных степеней и столбцов. Если не указано иное, A — полумагическая матрица над F₃. Для перестановки σ матрица Pσ имеет единицу в клетке (i,σ(i)) и нули в остальных. P и Q обозначают соответственно число положительных и отрицательных вхождений.

## Результаты

### 1. Теорема — точное максимальное число слагаемых над F₃

[Страница английской статьи 1](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=1) · [Страница русского перевода 2](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf#page=2)

Для каждого целого $n\ge6$,


$$
M(n)=\beta(n,3)=\left\lceil \frac{4n}{3}\right\rceil.
$$

[`Myerson.exact_support`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactSupportSolutionDev.lean#L6) — Точная теорема, являющаяся настроенной целью независимой проверки Comparator (принятый экспорт доказательства).

### 2. Лемма — знаковое представление

[Страница английской статьи 2](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=2) · [Страница русского перевода 2](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf#page=2)

Для неотрицательных целых $P,Q$ представление ровно $P$ положительными и $Q$ отрицательными вхождениями перестановочных матриц существует тогда и только тогда, когда существуют неотрицательные целочисленные матрицы $p,q$ с постоянными целочисленными суммами строк и столбцов, соответственно $P,Q$, и $p-q\equiv A\pmod3$. Минимальная длина знакового списка равна $\beta(A)$.

[`signed_lift_iff`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L548) · [`signed_to_field_support`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L1876) — Целочисленный подъём и переход от знаковых списков к носителю над полем (обратный переход дан в статье).

### 3. Лемма — округление с сохранением категорий

[Страница английской статьи 3](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=3) · [Страница русского перевода 3](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf#page=3)

Пусть $x_{ij}\in[0,1]$ рациональны, суммы по их строкам и столбцам целые, а каждая клетка принадлежит одной из конечного числа категорий. Существует бинарная матрица $X$ с теми же суммами строк и столбцов, в которой сумма по каждой категории в каждой строке и каждом столбце равна либо округлению вниз, либо округлению вверх соответствующей дробной суммы. Клетка с $x_{ij}=0$ или $1$ сохраняет это значение.

[`category_round`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L852) — Декларация входит в принятый экспорт решения; не обязательно отдельная цель проверки

### 4. Лемма — нулевая общая сумма

[Страница английской статьи 4](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=4) · [Страница русского перевода 4](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf#page=4)

Если общая сумма равна нулю, то $\beta(A)\le2\left\lceil 2n/3\right\rceil$.

[`zero_lift`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L440) — Декларация входит в принятый экспорт решения; не обязательно отдельная цель проверки

### 5. Лемма — точный профиль поправок

[Страница английской статьи 4](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=4) · [Страница русского перевода 5](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf#page=5)

Знаковые списки длин $P,Q$ существуют тогда и только тогда, когда существуют описанный выше выбор клеток и неотрицательные целочисленные профили строк и столбцов $U,V$, каждый из которых отдельно сбалансирован между строками и столбцами, удовлетворяющие условиям


$$
d_\ell=t_\ell+V_\ell-U_\ell,\qquad
 y_\ell\le P-t_\ell-2U_\ell-V_\ell .\tag{1}
$$

[`exact_profile_iff_signed`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L2106) — Связанный исходник; декларация не входит в принятый экспорт решения

### 6. Лемма — дополнение повторяющихся строк

[Страница английской статьи 5](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=5) · [Страница русского перевода 6](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf#page=6)

Пусть $h>0$ строк имеют одно и то же слово без нулевых элементов, равное двум на множестве столбцов $C$ и единице вне его. Зафиксируем сбалансированные целочисленные профили поправок с нулевыми поправками на этих $h$ строках. Пусть помеченные (остальные) строки имеют дробные выборы, удовлетворяющие их построчным ограничениям, а $D_j$ — остаточная степень выбора по столбцу после вычитания их вклада из требуемой степени в (1). Если $0\le D_j\le h$, вклады помеченных строк вместе с оставшимися нагрузками клеток с остатком два укладываются в ограничения столбцов и


$$
\sum_{j\in C}D_j\le h(P-t_R),
$$


где $t_R$ — общая целевая степень повторяющихся строк, то существует знаковое представление с заданными числами вхождений.

[`complete_scaled`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/UniformCompletionDev.lean#L112) — Масштабированное дополнение для общей суммы один; статья формулирует общий рациональный вариант.

### 7. Предложение — примеры, достигающие нижней границы

[Страница английской статьи 5](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=5) · [Страница русского перевода 6](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf#page=6)

Для каждого $n\ge6$ существует полумагическая матрица с $\beta(A)\ge\left\lceil 4n/3\right\rceil$.

[`field_lower`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L7546) · [`lower_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L768) — Нижняя оценка над полем и примеры для знаковых списков.

### 8. Лемма — два паросочетания

[Страница английской статьи 7](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=7) · [Страница русского перевода 7](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf#page=7)

Пусть $n\ge4$ и общая сумма равна единице. Существуют перестановки $\sigma,\tau$ такие, что $W=P_\sigma+P_\tau$ как целочисленная матрица удовлетворяет $W_{ij}\le1$ на клетках с остатком два. Если $W_{ij}>0$ в нулевой клетке, то и её строка, и её столбец содержат ещё один нуль.

[`allowed_matching`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L7116) · [`second_matching`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L47) — Первое и второе паросочетания соответственно.

### 9. Предложение — верхняя граница в классе остатка один

[Страница английской статьи 7](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=7) · [Страница русского перевода 8](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf#page=8)

Если $n=3m+1$ при $m\ge2$, то каждая полумагическая матрица $A$ удовлетворяет $\beta(A)\le4m+2$.

[`modOne_within`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L467) · [`sharp_modOne`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L502) — Полная верхняя оценка для знаковых списков и результат над полем.

### 10. Лемма — порядок 3m+2

[Страница английской статьи 8](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=8) · [Страница русского перевода 9](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf#page=9)

При $m\ge2$ каждая полумагическая матрица порядка $3m+2$ допускает знаковый список длины не более $4m+3$.

[`sharp_modTwo`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L511) · [`sharp_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/FinalDev.lean#L772) — Полная оценка над полем; переход к знаковым спискам по лемме 2.

### 11. Лемма — порядок, кратный трём, общая сумма один

[Страница английской статьи 9](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=9) · [Страница русского перевода 10](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf#page=10)

При $m\ge2$ каждая матрица порядка $3m$ с общей суммой один допускает знаковое представление длины не более $4m$.

[`global_sharp`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactGlobalDev.lean#L61) · [`backward_one_complete`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactGlobalDev.lean#L56) · [`signed_or_directional_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/SmallDirectionalDev.lean#L94) — Полный глобальный результат, заключительный обратный случай и начальное сведение; переход от верхней оценки над полем к списку по лемме 2.

### 12. Следствие — оценка Мейерсона для всех положительных порядков

[Страница английской статьи 11](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=11) · [Страница русского перевода 12](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf#page=12)

Для каждого положительного целого $n$ и каждой полумагической матрицы $A$ порядка $n$ над $\mathbb{F}_3$ выполняется $\beta(A)\le\left\lceil 3n/2\right\rceil$.

[`myerson_upper`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L1921) — Связанный исходник; декларация не входит в принятый экспорт решения

Исследование выполнено при существенной помощи GPT-6.2.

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
- [Verification](https://timurautomation.github.io/mathematical-proofs/ru/myerson/#verification)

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
