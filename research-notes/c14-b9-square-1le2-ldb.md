# Type-B locating domination for up to two targets on the square grid

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Локализующие коды типа B для двух целей на квадратной решётке

На бесконечной квадратной решётке детекторы видят соседние по стороне клетки. Целей может быть ноль, одна или две, и они находятся только в клетках без детекторов. По общему набору сработавших детекторов нужно однозначно восстановить все цели. Какова минимальная плотность детекторов?

Минимум 19/42; обе границы Das, Lehtilä, Nandi и Sen улучшены.

Точный минимум без ограничений на периодичность — 19/42.

Границы / Bounds: 19/42, 19/42

Das, Lehtilä, Nandi и Sen получили [2/5, 5/11]. Мы улучшили конструкцию и доказали новый точный минимум.

- [Das–Lehtilä–Nandi–Sen](https://doi.org/10.1016/j.disc.2026.115311)

1. Рассматриваются только цели вне выбранного множества. Сигнал от одной или двух целей — объединение их наборов детекторов. Совпадение сигналов имеет связный свидетель не более чем из четырёх целей диаметра ≤6.
2. В каждом окне 5×5 собираются все 1373 обязательных условия различения, включая положения целей. Доли и противоположные переносы превращаются в точную нижнюю оценку.
3. Независимый перебор всех 2²⁵ масок проверяет 9 692 705 допустимых; сумма исправленных зарядов даёт 19/42 без предположения периодичности.
4. Периоды (14,0),(8,3) с 19 выбранными классами. 46 491 буквальная сигнатура в локальных областях проверена; лемма о связном свидетеле распространяет проверку на всю плоскость.

Формальная проверка приостановлена.

## Type-B locating domination for up to two targets on the square grid

On the infinite square grid detectors see side-neighbor cells. There may be zero, one or two targets, all outside detector cells. Recover the entire target set from the union of detector reports. What is the minimum detector density?

The minimum is 19/42; both bounds of Das, Lehtilä, Nandi and Sen are improved.

The exact unrestricted minimum is 19/42.

Границы / Bounds: 19/42, 19/42

Das, Lehtilä, Nandi and Sen gave [2/5, 5/11]. We improved the construction and proved the exact minimum.

- [Das–Lehtilä–Nandi–Sen](https://doi.org/10.1016/j.disc.2026.115311)

1. Targets lie outside the selected set. The signal from one or two targets is their union of detectors. A collision has a connected witness of at most four targets with diameter ≤6.
2. Collect all 1,373 necessary separation conditions in a 5×5 window, including target locations. Shares and opposite transfers yield an exact lower charge.
3. Independent enumeration checks 9,692,705 admitted masks among all 2²⁵. Summing corrected charges gives 19/42 without periodicity.
4. Periods (14,0),(8,3) select 19 classes. All 46,491 literal local union signatures are checked; the connected-witness lemma extends the check to the plane.

Formal verification is paused.
