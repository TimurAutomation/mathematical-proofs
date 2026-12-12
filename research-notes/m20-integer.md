# Integer semimagic matrices

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Целочисленные полумагические матрицы

Целочисленная матрица 4×4 имеет одинаковые суммы всех строк и столбцов. Среди матриц, для разложения которых необходимо десять различных матриц перестановок, требуется найти минимально возможный максимальный модуль элемента.

Известна конструкция с H=48. Для H≤47 исключены целые семейства подъёмов, но не весь класс матриц.

Известна проверенная конструкция с H=48. Для H≤47 исключены все целочисленные подъёмы 16 выбранных циклических доноров; 46 589 допустимых по диапазону сдвигов не дали решения. В отдельной конечной классификации исключены 4630 из 5752 исходных пар (основное доказательство или перенос), 1122 остаются.

Продолжение нашей работы о минимальном числе перестановочных матриц в разложении. От поля F₃ переходим к новым полям, группам и целочисленным коэффициентам либо к классификации достигающих матриц.

- [Leep–Myerson (1999)](https://doi.org/10.2307/2589146)

1. Для целочисленной полумагической матрицы 4×4 необходимость десяти перестановок проверяется ненулевыми значениями всех 7813 нормалей. Высота H — максимальный модуль элемента.
2. Чтобы найти пример H≤47, рассматриваются все сюръективные проекции 16 выбранных конечных групп в их максимальную циклическую компоненту, затем все целые подъёмы с нужными суммами строк и столбцов.
3. Получены 704 проекции, 31 214 целых форм и 46 589 допустимых по диапазону сдвигов. Независимый алгоритм непосредственно проверяет все нормали; каждый такой кандидат исключён.
4. Проверенный пример H=48 сохраняется. Отсутствие H≤47 в этих семействах не исключает все целые матрицы; точный минимум высоты открыт.

Конечное исключение H≤47 — не процент доказательства

| Область | Количество | Значение |
| --- | --- | --- |
| Все исходные пары | 5752 | Конечная классификация |
| Исключено основным доказательством или переносом | 4630 | Ограниченные исключения |
| Независимое прямое воспроизведение | 1689 | Подмножество исключённых |
| Оставшиеся пары | 1122 | Не решены |

Доказать невозможность H≤47 во всём исходном классе либо найти меньший пример.

## Integer semimagic matrices

An integer 4×4 matrix has a common row and column sum. Among matrices requiring ten distinct permutation matrices in a decomposition, minimize the largest absolute entry.

A construction with H=48 is known; families of lifts with H≤47 have been excluded, not every possible matrix.

A checked construction has H=48. For H≤47, all integer lifts of 16 selected cyclic donors were excluded; none of 46,589 range-compatible translations yielded a witness. In a separate finite classification 4,630 of 5,752 original pairs are excluded by primary or transported arguments, with 1,122 remaining.

This continues our work on minimal permutation-matrix support, extending from F₃ to other fields, groups and integers, or to the classification of extremizers.

- [Leep–Myerson (1999)](https://doi.org/10.2307/2589146)

1. For an integer semi-magic 4×4 matrix, necessity of ten permutations is tested by nonzero values of all 7,813 normals. Height H is the maximum absolute entry.
2. To seek H≤47, enumerate all surjective projections of 16 chosen finite groups onto their maximal cyclic component, then all integer lifts with correct line sums.
3. There are 704 projections, 31,214 integer shapes and 46,589 range-compatible translations. Independent direct evaluation of all normals excludes every candidate.
4. The verified H=48 witness remains. Failure of these families does not exclude every integer matrix; exact minimum height is open.

Finite exclusion of H≤47 — not proof completion

| Scope | Count | Interpretation |
| --- | --- | --- |
| All original pairs | 5752 | Finite classification |
| Primary or transported exclusions | 4630 | Scoped exclusions |
| Independent direct reproduction | 1689 | Subset of exclusions |
| Remaining pairs | 1122 | Unresolved |

Exclude H≤47 throughout the original class or find a smaller example.
