# Identifying walks on the king grid

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Идентифицирующие обходы королевской решётки

Король должен пройти по доске n×n так, чтобы набор посещённых клеток среди каждой клетки и её восьми соседей был непустым и отличал её от всех остальных. Считаем все посещения, включая повторные. Каково минимальное отношение числа посещений к n² при больших n?

Точный минимум 1/4 вместо прежнего интервала Цудзимуры [28/113,1/4].

Точный минимум без ограничений на периодичность — 1/4.

Границы / Bounds: 1/4, 1/4

Цудзимура поставил границы 28/113 и 1/4. Новая оценка учитывает стоимость повторных посещений и достигает верхней границы.

- [Tsujimura](https://doi.org/10.5281/zenodo.23978867)

1. Стоимость — число посещений M, включая повторы, а не число различных клеток K. Для L листьев графа посещённых клеток M−K≥L−2.
2. В каждом допустимом окне 5×5 проверяются непустые различные сигнатуры, связность через границу и точная новая таблица переносов. Она поднимает прежнюю локальную оценку 28/113 до 1/4.
3. Независимый алгоритм перебирает все 33 554 432 ориентированные маски и проверяет 4 622 336 обратных переносов. Минимальный нормированный заряд равен 1/4.
4. Суммирование с граничной поправкой даёт M≥n²/4−O(n). Известный явный обход имеет стоимость не более n²/4+36n; деление на n² даёт точный предел.

Lean и проверка соответствия завершены; дальнейшая научная приёмка и оформление относятся к выпуску.

## Identifying walks on the king grid

A king must walk on an n×n board so that the visited cells among each cell and its eight neighbors form a nonempty set unique to that cell. Count all visits, including repeats. What is the limiting minimum number of visits divided by n²?

The exact minimum is 1/4, closing Tsujimura’s interval [28/113,1/4].

The exact unrestricted minimum is 1/4.

Границы / Bounds: 1/4, 1/4

Tsujimura established bounds 28/113 and 1/4. The new lower bound accounts for repeated visits and reaches the upper bound.

- [Tsujimura](https://doi.org/10.5281/zenodo.23978867)

1. Cost M counts visits including repeats, not distinct cells K; for L leaves of the visited graph M−K≥L−2.
2. Each admissible 5×5 window satisfies signature and boundary connectivity tests. A new exact transfer table raises the previous local estimate 28/113 to 1/4.
3. Independent enumeration checks all 33,554,432 oriented masks and 4,622,336 reverse transfer entries; the normalized minimum is 1/4.
4. Summation with boundary cost gives M≥n²/4−O(n). The known explicit walk costs at most n²/4+36n; division by n² gives the limit.

Lean and Comparator are complete; scientific acceptance and manuscript preparation are separate.
