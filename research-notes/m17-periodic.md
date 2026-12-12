# Periodic-mask domination defects

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Аффинно-периодический закон для повторяющихся масок

Рассмотрим длинные сетчатые полосы, в которых один и тот же рисунок отверстий повторяется вдоль длины. Как меняются минимальные размеры обычного и независимого доминирующих множеств, их разность и случаи равенства при увеличении числа повторов?

Статья о рекурсивных перфорированных графах даёт критерий для фиксированной конфигурации. Новая теорема описывает сразу все достаточно длинные повторения: линейный рост с периодической поправкой и периодический закон равенства двух чисел доминирования.

Для фиксированной ширины, повторяемого мотива и фиксированных краёв оба числа доминирования со временем аффинны с периодической поправкой; длины равенства эффективно в конечном счёте периодичны.

В опубликованной статье о рекурсивных перфорированных графах получен критерий для фиксированной маски. Новое исследование рассматривает последовательность сеток, где один и тот же мотив отверстий повторяется с ростом длины. Это новый результат о зависимости оптимума от длины, а не повторение опубликованного критерия.


1. Каждый ряд выбранных вершин задаётся битовой маской; состояние хранит ещё не покрытые вершины предыдущего ряда. Для независимого доминирования дополнительно запрещается соседство выбранных вершин.
2. Префикс, повторяющийся мотив и суффикс становятся переходами конечного графа; каждый путь соответствует одному допустимому множеству, вес равен его размеру.
3. Оптимизация длины пути даёт аффинный закон с периодической поправкой для каждого остатка. Сравнение соседних длин с ограниченной граничной ценой выравнивает наклоны.
4. Отсюда разность двух чисел либо ограниченно периодична, либо линейно растёт; множество длин с равенством эффективно в конечном счёте периодично. Произвольные меняющиеся маски не охвачены.

Авторский аргумент подготовлен; требуется самостоятельная проверка полной теоремы. Произвольные непериодические маски не входят в это утверждение.

## Periodic-mask domination defects

Consider long grid strips with a fixed pattern of holes repeated along their length. How do the ordinary and independent domination numbers, their difference, and equality cases depend on the number of repetitions?

The recursive-perforated-graphs paper gives a criterion for a fixed configuration. The new theorem describes every sufficiently long repetition: affine growth with periodic correction, and an ultimately periodic equality law for the two domination numbers.

Fixed width, repeated motif and fixed finite boundaries: both domination numbers are eventually affine with periodic residual; equality lengths are effectively ultimately periodic.

The published recursive perforated graphs paper gives a criterion for a fixed mask. The new work concerns a sequence of grids with the same hole motif repeated as length grows: a new result about how the optimum depends on length, not a repetition of the published criterion.


1. Represent selected vertices of each row by a bitmask; the state stores pending uncovered vertices from the previous row. Independence additionally forbids adjacent selections.
2. Compile prefix, repeated motif and suffix into a finite graph. Each path corresponds to one feasible set, with weight equal to cardinality.
3. Path optimization gives affine laws with periodic corrections on residue classes. Bounded boundary changes between lengths force common slopes.
4. The difference of the two numbers is eventually bounded periodic or grows linearly; equality lengths are effectively ultimately periodic. Arbitrarily changing masks are outside scope.

The author argument is ready for review; arbitrary aperiodic masks are outside this theorem.
