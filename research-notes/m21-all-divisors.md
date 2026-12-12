# Exact residue-class partitions with any common divisor

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Точные разбиения на классы вычетов с произвольным общим делителем

Для любого фиксированного d≥2 и любого ε>0 можно ли разбить каждый достаточно длинный отрезок целых чисел на полные непересекающиеся классы вычетов с различными модулями, кратными d, не менее чем двумя числами в каждом классе и суммой обратных модулей не больше 1+ε?

Предложено полное доказательство существования для любого фиксированного d≥2 и достаточно больших длин. Предыдущий подход Sniper оставлял непокрытые точки.

Для каждого d≥2, H с log(H/2)>d и ξ>0 существуют точные разбиения при всех достаточно больших n с различными модулями, кратными d, и весом ≤1+ξ.

Предыдущие конструкции давали почти полное покрытие или точные разбиения для отдельных делителей. Наш аргумент использует общий резерв модулей для всех классов по модулю d и завершает покрытие.

- [Мейерсон, Пун и Симпсон (2009)](https://doi.org/10.1016/j.disc.2009.02.002)
- [Kahn (1996)](https://doi.org/10.1006/jcta.1996.0001)

1. Разделить отрезок на d классов по модулю d. Локальный класс с шагом m становится полным исходным классом с шагом dm.
2. Назначить дробные веса классам с 2–H точками. Условие log(H/2)>d оставляет общий запас ёмкости модулей во всех d частях.
3. Заранее выделить непересекающиеся резервные пары и тройки. После их удаления восстановить точные дробные степени точек спектральным аргументом, не исчерпывая общую ёмкость.
4. Теорема Kahn о раскраске даёт почти полное непересекающееся покрытие с различными модулями. Зарезервированные группы поглощают оставшиеся o(n) точек, сохраняя различие модулей.
5. При малых параметрах резерва суммарный вес не превышает 1+ξ. Это полный авторский аргумент; проверке подлежит его применение к исходной задаче, в том числе внешняя теорема о раскраске.

Независимо проверить полный аналитический переход и применимость теоремы Kahn; это проверка аргумента, не только переписывание в Lean.

## Exact residue-class partitions with any common divisor

For every fixed d≥2 and ε>0, can every sufficiently long integer interval be partitioned into disjoint full residue classes with distinct moduli divisible by d, at least two integers per class, and reciprocal-modulus sum at most 1+ε?

A complete author argument is proposed for every d≥2; the earlier Sniper packing left uncovered points.

For each d≥2, H with log(H/2)>d and ξ>0, exact partitions exist for every sufficiently large n, with distinct moduli divisible by d and heft ≤1+ξ.

Previous constructions gave near-full packings or exact partitions for individual divisors. Our argument shares a modulus reservoir across all d lanes and completes the covering.

- [Myerson–Poon–Simpson (2009)](https://doi.org/10.1016/j.disc.2009.02.002)
- [Kahn (1996)](https://doi.org/10.1006/jcta.1996.0001)

1. Split the interval into d residue lanes; a local step m lifts to a full class of step dm.
2. Assign fractional weights to classes of size 2–H. The condition log(H/2)>d leaves shared modulus capacity across all lanes.
3. Reserve disjoint pairs and triples, then repair fractional point degrees spectrally without exhausting shared modulus capacity.
4. Kahn’s coloring theorem gives an almost-perfect disjoint cover with distinct moduli; reserved gadgets absorb o(n) leftovers.
5. Small reserve parameters give heft at most 1+ξ. The author argument, including its use of the coloring theorem, awaits independent review.

Independently review the full argument and its use of Kahn’s theorem before formalization.
