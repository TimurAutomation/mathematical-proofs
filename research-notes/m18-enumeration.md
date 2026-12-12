# Counting optimal configurations in perforated strips

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Подсчёт оптимальных конфигураций в перфорированных полосах

В сетке 3w×3h удалена центральная клетка каждого блока 3×3. При фиксированной ширине нужно посчитать все различные минимальные доминирующие множества (в том числе независимые) и определить, как их число растёт с длиной h.

Статья Domination давала точные подсчёты и рост для отдельных ширин. Теперь для любой фиксированной ширины и фиксированных краёв получен алгоритм точного подсчёта и определения типа роста.

Для фиксированной ширины и граничных условий получено рабочее описание с помощью регулярного языка. Оно даёт точное рекуррентное соотношение и способ классифицировать рост.

Исследование перфорированных решёток начинается с задачи Allan Bickle о доминировании конечных ковров. Наши работы развивают её в сторону прямоугольников, произвольных масок, структурных критериев и подсчёта оптимальных множеств.

- [Allan Bickle — OEIS A291775](https://oeis.org/A291775)

1. Для полосы фиксированной ширины каждый выбранный набор соответствует ровно одному слову из масок рядов. Состояние запоминает предыдущий выбор и ещё не покрытые вершины.
2. Три ряда одного повторяющегося блока образуют помеченное ребро конечного мультиграфа. Разные физические выборы не сливаются в одно ребро, поэтому сохраняется точный подсчёт.
3. По конечному графу выделяется регулярный язык оптимальных путей: вес пути совпадает с мощностью множества. Матрица переходов даёт рекурсию количества и определяет тип роста.
4. Алгоритм применим для любой фиксированной ширины и фиксированных граничных условий. Явная классификация только по ширине без выполнения алгоритма не получена.

Явная классификация только по ширине, без запуска алгоритма, остаётся отдельной задачей; общий конструктивный результат подготовлен к проверке.

### Точная рекурсия подсчёта для ширины 4

В сетке 3w×3h удалена центральная клетка каждого блока 3×3. При фиксированной ширине нужно посчитать все различные минимальные доминирующие множества (в том числе независимые) и определить, как их число растёт с длиной h.

Обычная рекурсия при n≥11; скорость роста — положительный корень ρ³−ρ²−1=0. Стабилизация независимого числа 4608 при h≥7 уже известна.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

## Counting optimal configurations in perforated strips

In a 3w×3h grid remove the central cell of every 3×3 block. At fixed width, count all distinct minimum dominating sets, including the independent variant, and determine their growth with length h.

Domination gave counts and growth for specific widths. The new theorem supplies an exact counting and growth-classification algorithm for every fixed width and fixed boundary.

For fixed width and boundary conditions, a regular-language description gives an exact counting recurrence and an effective growth classification.

The perforated-grid series starts from Allan Bickle’s finite carpet domination problem. Our papers extend it to rectangles, arbitrary masks, structural criteria and counting optimal sets.

- [Allan Bickle — OEIS A291775](https://oeis.org/A291775)

1. For a fixed-width strip, each selected set corresponds to exactly one row-mask word. States record the previous selection and pending uncovered vertices.
2. Three rows of one repeated block form a labeled edge of a finite multigraph. Distinct physical choices remain distinct edges, preserving counts.
3. The finite graph yields a regular language of optimal paths, whose weights equal cardinalities. Its transition matrix gives an exact counting recurrence and growth classification.
4. The algorithm works for any fixed width and fixed boundaries. An explicit width-only classification without running it is not established.

An explicit classification by width alone remains a separate question; the constructive theorem is ready for review.

### Exact counting recurrence for width four

In a 3w×3h grid remove the central cell of every 3×3 block. At fixed width, count all distinct minimum dominating sets, including the independent variant, and determine their growth with length h.

Ordinary recurrence for n≥11; exponential growth rate is the positive root of ρ³−ρ²−1=0. Independent count 4608 for h≥7 was already known.

The stated scope has a working proof; claims outside that scope are separate.
