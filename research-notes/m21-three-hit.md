# Residue-class partitions with at least three hits

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Разбиения на классы вычетов с не менее чем тремя элементами

Можно ли для любого ε>0 и каждого достаточно большого n разбить числа от 0 до n−1 на непересекающиеся полные классы вычетов с различными модулями, не менее чем тремя числами в каждом классе и суммой обратных модулей не больше 1+ε?

Предложено полное доказательство существования для достаточно больших длин; прежний механизм с классами из двух элементов здесь не подходит.

При фиксированных d≥1 и H с log(H/3)>d для всех достаточно больших n существуют точные разбиения с различными модулями, кратными d, 3–H элементами в классе и весом ≤1+ξ.

Продолжение нашей конструкции разбиений с произвольным общим делителем. Здесь каждый класс содержит не менее трёх элементов; для этого заменён механизм завершения покрытия.

- [Мейерсон, Пун и Симпсон (2009)](https://doi.org/10.1016/j.disc.2009.02.002)
- [Kahn (1996)](https://doi.org/10.1006/jcta.1996.0001)

1. Обычные резервные пары недопустимы: каждый класс теперь должен содержать минимум три точки.
2. Использовать группы с двумя разбиениями: второе освобождает ровно одну выбранную точку. Рациональный сертификат из семи расширений покрывает весь нормированный отрезок [0,1].
3. Для оставшейся точки выбирается полный класс из трёх или четырёх точек, остальные точки освобождаются из резервных групп. Все модули остаются различными.
4. Новая спектральная оценка для классов размера три и четыре восстанавливает дробное покрытие; округление и поглощение остатка используют общую схему предыдущего доказательства.
5. Получается существование для каждого достаточно большого n при log(H/3)>d. Не утверждается конкретный порог n; необходимо проверить всю аргументацию.

Проверить аналитический аргумент и конечные рациональные сертификаты; точный порог длины не заявлен.

## Residue-class partitions with at least three hits

For every ε>0 and every sufficiently large n, can the integers from 0 to n−1 be partitioned into disjoint full residue classes with distinct moduli, at least three integers per class, and reciprocal-modulus sum at most 1+ε?

A full author argument is proposed for all sufficiently large lengths; earlier two-element absorbers cannot be used.

For fixed d≥1 and H with log(H/3)>d, exact disjoint coverings exist for all sufficiently large n, using distinct moduli divisible by d, 3–H hits and heft ≤1+ξ.

This extends our partition construction with an arbitrary common divisor. Every class now contains at least three elements, requiring a different completion mechanism.

- [Myerson–Poon–Simpson (2009)](https://doi.org/10.1016/j.disc.2009.02.002)
- [Kahn (1996)](https://doi.org/10.1006/jcta.1996.0001)

1. Two-point reserves are forbidden because every class must contain at least three points.
2. Use gadgets with two partitions, the second releasing exactly one point. A seven-step rational certificate covers the full normalized interval [0,1].
3. Absorb a leftover point with a full class of three or four points, releasing the other points from reserves. Moduli remain distinct.
4. A new spectral bound for classes of sizes three and four repairs fractional coverage; rounding and absorption reuse the preceding argument.
5. This yields existence for all sufficiently large n when log(H/3)>d. No explicit threshold n is claimed; the full argument needs review.

Review the analytic argument and exact rational certificates; no explicit length threshold is claimed.
