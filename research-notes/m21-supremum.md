# Maximum heft of residue-class partitions

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Максимальный вес разбиений на классы остатков

Разобьём конечный отрезок целых чисел на непересекающиеся полные классы вычетов с различными модулями, каждый из которых содержит хотя бы два числа. Каков супремум суммы обратных модулей по всем таким разбиениям и всем длинам отрезка? Достигается ли он на конечном отрезке?

Получена общая верхняя оценка Hsup ≤132862410801/122800000000. Последние проверки исключают дополнительные семейства, но сам предел не изменился.

Общая верхняя граница Hsup — 132862410801/122800000000; отдельная верхняя граница Cmax — 81141768913112774033/75000000000000000000. Последние совместные исключения сохраняют эти оценки.

Вопрос о точном супремуме веса относится к исследованиям конечных разбиений на классы вычетов с различными модулями. Здесь развиваются общие верхние оценки.

- [Мейерсон, Пун и Симпсон (2009)](https://doi.org/10.1016/j.disc.2009.02.002)

1. Исходная задача охватывает все конечные точные разбиения на полные классы с различными модулями. Максимальная сумма обратных модулей может достигаться на исключительной конечной длине.
2. Для фиксированной длины остаточное разбиение выбирает по одному варианту каждого модуля и покрывает каждую активную точку ровно один раз. Совместные ограничения учитывают фактическое потребление точек, а не независимые минимумы.
3. Численные кандидаты на цены проверяются точными целочисленными неравенствами по буквальным вариантам; независимый просмотр исходных классов и обратная динамика проверяют ограниченные исключения.
4. Новая проверка не меняет общий предел 132862410801/122800000000. Предел для асимптотической задачи другой; точный супремум и достижимость остаются открытыми.

Нужны совпадающие нижняя и верхняя оценки и решение вопроса о достижимости.

## Maximum heft of residue-class partitions

Partition a finite integer interval into disjoint full residue classes with distinct moduli, each containing at least two integers. What is the supremum of the sum of reciprocal moduli over all such partitions and lengths? Is it attained on a finite interval?

A universal upper bound Hsup ≤132862410801/122800000000 is established in the current author work. Later exclusions did not change the endpoint.

The global supremum Hsup is bounded above by 132862410801/122800000000; the separate Cmax upper bound is 81141768913112774033/75000000000000000000. Recent joint class exclusions retain these bounds.

The exact supremum of heft belongs to the study of finite partitions into residue classes with distinct moduli. Here we develop universal upper bounds.

- [Myerson–Poon–Simpson (2009)](https://doi.org/10.1016/j.disc.2009.02.002)

1. The original question covers all finite exact partitions into full classes with distinct moduli. An exceptional finite length may attain the maximal reciprocal sum.
2. At fixed length, residual partitions choose one option per modulus and cover each active point exactly once. Joint inequalities account for actual point consumption, not independent minima.
3. Numerical price candidates are checked by exact integer inequalities over literal options; an independent class scan and reverse dynamic program verify scoped exclusions.
4. The new check leaves the overall upper bound 132862410801/122800000000 unchanged. The asymptotic bound is separate; exact supremum and attainment remain open.

Matching lower and upper bounds and attainment remain unresolved.
