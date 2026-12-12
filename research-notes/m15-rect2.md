# Integer demand-two domination of all large rectangles

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Точное целочисленное доминирование при спросе 2

На прямоугольной сетке ставим целые неотрицательные веса. В каждой клетке вместе с её соседями по стороне должно быть не меньше двух единиц веса. Сколько единиц нужно всего?

Предыдущая статья давала общие нижние оценки. Теперь для любого прямоугольника, обе стороны которого не меньше 11, получена точная формула, включая все исключения. Например, на 20×20 минимум 176.

Пусть m — меньшая сторона, n — большая, обе не менее 11. Обозначим U=⌊(2mn+2m+2n)/5⌋−I, где I=1, если обе стороны дают остаток 4 при делении на 5, иначе I=0. Точные значения приведены в таблице; квадрат 20×20 требует ровно 176 единиц веса.

Утверждение 14 нашей опубликованной статьи v2 даёт общую нижнюю оценку ⌈qL(m,n)⌉ и усиливает прежнюю дробную оценку Hare при указанных размерах. Это ещё не точное значение для каждого прямоугольника. В новой работе построены достигающие минимумы конструкции и совпадающие нижние оценки для всей области m,n≥11.

- [Ли и Лю](https://arxiv.org/abs/2502.00134)

1. Построения из 36 базовых прямоугольников, боковых и угловых продолжений на пять клеток дают достигаемую верхнюю оценку U для всех размеров ≥11.
2. Ширины 11 и 12 решаются точной рекурсией физического дефицита. Для ширин 13–17 используется совместный автомат границы и отдельные конечные исключения.
3. Для ширин ≥18 полная периодическая структура оставляет девять конечных прямоугольников. Проверяются все совместимые углы, полосы и заполнения общего ядра. 116 последних строк и 17 условных угловых задач исключены независимыми точными минимумами.
4. Таким образом, меньший вес невозможен в каждом оставшемся случае, а конструкции достигают заявленных формул. Например, на 20×20 точный минимум 176; стороны <11 и спрос ≥3 не входят в теорему.

Точный минимум суммарного веса при спросе 2

| Меньшая сторона m | Минимум | Поправка |
| --- | --- | --- |
| 11 | ⌊24n/5⌋+4 | Вычесть 1 при n ∈ {14,15,17,19,20,24,25,29} |
| 12 | ⌊26n/5⌋+4 | Вычесть 1 при n=21 |
| 13 | U | Вычесть 1 при n ∈ {13,15,18,20} |
| 14 | U | Вычесть 1 при n ∈ {15,17,22} |
| 15 | U | Вычесть 1 при n ∈ {15,20,21} |
| 16 | U | Вычесть 1 при n ∈ {16,17,19} |
| 17 | U | Вычесть 1 при n=17 |
| ≥18 | U | Нет |

Полное решение указанной области получено и вычислительно перепроверено; сквозная формальная проверка ещё не принята.

## Integer demand-two domination of all large rectangles

Assign nonnegative integer weights to a rectangular grid; every cell and its side-neighbors must receive total weight at least two. Minimize total weight.

The earlier paper gave general lower bounds. We now have exact formulas for every rectangle with both sides at least 11, including all exceptions; e.g. 20×20 needs 176.

Let m be the shorter side and n the longer, both at least 11. Set U=⌊(2mn+2m+2n)/5⌋−I, where I=1 if both sides are 4 modulo 5 and 0 otherwise. The table gives exact values; a 20×20 square requires exactly 176 units of weight.

Statement 14 of our published v2 paper proves the general lower bound ceil(q L(m,n)); at demand two it improves the earlier Hare fractional bound in the stated range. It does not give the exact optimum for every rectangle. The new result gives a matching construction and lower bound throughout the domain m,n≥11.

- [Lee–Liu](https://arxiv.org/abs/2502.00134)

1. Constructions from 36 base rectangles with five-step side and corner extensions give attainable U for all dimensions ≥11.
2. Widths 11 and 12 use an exact physical-deficit recurrence. Widths 13–17 use a coupled boundary automaton and finite exceptions.
3. For widths ≥18 the full periodic structure leaves nine finite rectangles. Exhaust compatible corners, strips and common-core fills. Independent exact minima exclude the final 116 rows and 17 conditional corner tasks.
4. Smaller weights are impossible throughout the remaining cases, and constructions attain the formulas. For 20×20 the optimum is 176; dimensions <11 and demands ≥3 are outside this theorem.

Exact minimum total weight at demand two

| Shorter side m | Minimum | Correction |
| --- | --- | --- |
| 11 | ⌊24n/5⌋+4 | Subtract 1 for n ∈ {14,15,17,19,20,24,25,29} |
| 12 | ⌊26n/5⌋+4 | Subtract 1 for n=21 |
| 13 | U | Subtract 1 for n ∈ {13,15,18,20} |
| 14 | U | Subtract 1 for n ∈ {15,17,22} |
| 15 | U | Subtract 1 for n ∈ {15,20,21} |
| 16 | U | Subtract 1 for n ∈ {16,17,19} |
| 17 | U | Subtract 1 for n=17 |
| ≥18 | U | None |

The full stated domain is solved with computational reproduction; end-to-end formal verification is not yet accepted.
