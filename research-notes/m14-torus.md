# Disjunctive domination on tori

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Дизъюнктивное доминирование на торах

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

Получены точные формулы для ряда ширин и бесконечных семейств, например 42×190 требует 1000 вершин, 54×300 — 2028. Новая общая нижняя оценка дефекта относится к нечётным ширинам.

Получена общая нижняя оценка дефекта для нечётной ширины a≥7 и n≥14: Δ≥n min(1/(4(a+6)),5/(18(a+14))). Для длинных чётных сторон получен асимптотический коэффициент 1/4.

Исследование продолжает задачи о дизъюнктивном доминировании на декартовых произведениях циклов; известные точные семейства служат отправной точкой для общих размеров.

- [Цяо, Ся и Хун](https://arxiv.org/abs/2605.19497)
- [Дрюс, Харрис и Рэндольф](https://arxiv.org/abs/1711.11116)

1. Сетка замкнута в обоих направлениях. Выбранная вершина даёт покрытие на расстоянии ≤1; иначе цели нужны две различные выбранные вершины на расстоянии ровно 2.
2. Для фиксированной ширины состояние по столбцам хранит физические недостающие сигналы. Допустимые замкнутые пути конечного графа соответствуют ровно исходным допустимым множествам, вес пути равен числу выбранных вершин.
3. Конечная формула сравнивает минимальные замкнутые пути и циклы, а для отдельных ширин выводятся явные аффинные законы. Дополнительные бюджетные неравенства дают нижнюю оценку дефекта при нечётной ширине.
4. Общий исходный интервал ⌈mn/8⌉…2⌈m/4⌉⌈n/4⌉ уточняется доказанными семействами. Эффективная конечная формула не равна универсальной простой формуле двух размеров.

Два точных случая для торов из рабочего доказательства

| Тор | Исходный интервал | Было | Сейчас |
| --- | --- | --- | --- |
| 42×190 | [998,1056] | [999,1000] | 1000 |
| 54×300 | [2025,2100] | [2027,2028] | 2028 |

Общий явный закон для двух произвольных размеров ещё не установлен.

### Первое точное аффинное семейство торов

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

Точный минимум для C₂ₐ×C₂ᵦ, b=a+4, при всех нечётных a≥3.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Второе точное аффинное семейство торов

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

Точный минимум для C₂ₐ×C₂ᵦ, b=2a+6, при всех нечётных a≥3.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Чётные квадратные торы

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

Точное значение для каждого чётного m≥6.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Классификация достижения округлённой площади тора

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

Для C₂ₐ×C₂ᵦ при нечётных a,b≥3 равенство достигается тогда и только тогда, когда a=b или |a−b|=2; иначе γ≥(ab+3)/2.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Точные семейства торов с произвольным числом швов

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

Для нечётных a≥5, k=2,3, b=ka+2j, |j|≤k; для k=4 — нечётные a≥7. Для k≥5 при нечётных a≥7, тех же смещениях и условиях 4k<a+6, 146k<(k+18)a+252.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Точная структурная формула для любого тора

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

Для всех m,n≥5 минимум вычисляется через конечный банк замкнутых путей и повторяемых циклов графа физических дефицитов. Это точный алгоритм, не простая явная формула двух размеров.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Дизъюнктивное доминирование тора ширины 10

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

При n≥5 ε=1 тогда и только тогда, когда n mod 14∈{3,5,7,9,13} и n≠5.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Дизъюнктивное доминирование тора ширины 5

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

Все n≥5; r=n mod 15, d=[0,4,2,3,4,2,3,1,2,3,1,2,3,4,2].

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Дизъюнктивное доминирование тора ширины 6

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

Все n≥5, r=n mod 10.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Дизъюнктивное доминирование тора ширины 7

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

Все n≥5, без дополнительных условий делимости.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Дизъюнктивное доминирование тора ширины 8

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

Все n≥8. Случай 4|n известен ранее.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Дизъюнктивное доминирование тора ширины 9

Сетка m×n замкнута по горизонтали и вертикали. Нужно выбрать минимум вершин так, чтобы любая невыбранная вершина имела выбранного соседа либо две разные выбранные вершины на расстоянии ровно два. Найти минимум для произвольных размеров.

Все n≥5, включая все конечные исключения.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

## Disjunctive domination on tori

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

Exact laws for several widths and infinite families; for example 42×190 needs 1000 and 54×300 needs 2028. A new lower defect bound applies to odd widths.

A general defect lower bound was obtained for odd width a≥7 and n≥14: Δ≥n min(1/(4(a+6)),5/(18(a+14))). For long even sides the asymptotic coefficient is 1/4.

The study continues disjunctive domination on Cartesian products of cycles, extending known exact families to general dimensions.

- [Qiao–Xia–Hong](https://arxiv.org/abs/2605.19497)
- [Drews–Harris–Randolph](https://arxiv.org/abs/1711.11116)

1. Both grid directions wrap. A vertex is covered at distance ≤1, otherwise it needs two distinct selected vertices at distance exactly two.
2. For fixed width, column states store actual pending reception deficits. Legal closed paths correspond exactly to feasible sets and path weight equals cardinality.
3. A finite formula compares minimum closed paths and cycles; explicit affine laws follow for individual widths. Further budget inequalities lower-bound the defect for odd widths.
4. The starting ⌈mn/8⌉…2⌈m/4⌉⌈n/4⌉ envelope is refined by proved families. An effective finite formula is not a simple universal two-variable law.

Two exact torus cases from the working proof

| Torus | Original | Before | Current |
| --- | --- | --- | --- |
| 42×190 | [998,1056] | [999,1000] | 1000 |
| 54×300 | [2025,2100] | [2027,2028] | 2028 |

The general explicit two-dimensional law remains open.

### First exact affine family of tori

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

Exact on C₂ₐ×C₂ᵦ, b=a+4, every odd a≥3.

The stated scope has a working proof; claims outside that scope are separate.

### Second exact affine family of tori

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

Exact on C₂ₐ×C₂ᵦ, b=2a+6, every odd a≥3.

The stated scope has a working proof; claims outside that scope are separate.

### Even square tori

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

Exact for even m≥6.

The stated scope has a working proof; claims outside that scope are separate.

### Rounded-area equality classification

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

For C₂ₐ×C₂ᵦ with odd a,b≥3, equality iff a=b or |a−b|=2; otherwise γ≥(ab+3)/2.

The stated scope has a working proof; claims outside that scope are separate.

### Exact torus families with arbitrary seam count

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

For odd a≥5, k=2,3, b=ka+2j, |j|≤k; for k=4 odd a≥7. For k≥5, odd a≥7, same offsets, provided 4k<a+6 and 146k<(k+18)a+252.

The stated scope has a working proof; claims outside that scope are separate.

### Exact structural formula for every torus

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

Every m,n≥5: the optimum equals the minimum over a finite bank of closed walks and repeated cycles in a physical deficit graph. This is an exact algorithm, not a simple bivariate closed form.

The stated scope has a working proof; claims outside that scope are separate.

### Disjunctive domination: torus of width 10

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

For n≥5, ε=1 iff n mod 14∈{3,5,7,9,13} and n≠5.

The stated scope has a working proof; claims outside that scope are separate.

### Disjunctive domination: torus of width 5

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

All n≥5; r=n mod 15, d=[0,4,2,3,4,2,3,1,2,3,1,2,3,4,2].

The stated scope has a working proof; claims outside that scope are separate.

### Disjunctive domination: torus of width 6

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

All n≥5, r=n mod 10.

The stated scope has a working proof; claims outside that scope are separate.

### Disjunctive domination: torus of width 7

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

All n≥5; no further divisibility condition.

The stated scope has a working proof; claims outside that scope are separate.

### Disjunctive domination: torus of width 8

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

All n≥8. The 4|n case is previously known.

The stated scope has a working proof; claims outside that scope are separate.

### Disjunctive domination: torus of width 9

An m×n grid wraps horizontally and vertically. Minimize the selected vertices so every unselected vertex has a selected neighbor or two distinct selected vertices at exactly distance two. Determine the minimum for arbitrary dimensions.

Every n≥5, including all finite exceptions.

The stated scope has a working proof; claims outside that scope are separate.
