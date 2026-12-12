# Error-correcting open-locating domination on the king grid

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Исправление ошибок в открытых локализующих множествах королевской решётки

На бесконечной шахматной доске каждый детектор видит восемь соседних клеток, но не собственную. Даже при одном ложном или пропущенном сигнале нужно обнаруживать цель и различать её положение. Какова минимальная плотность?

Минимум 4/9, то есть 44,44%. Нижняя оценка Jean и Seo 5/12 усилена до известной верхней.

Точный минимум без ограничений на периодичность — 4/9.

Границы / Bounds: 4/9, 4/9

Jean и Seo получили интервал [5/12, 4/9]. Мы построили точную нижнюю оценку, совпадающую с известной верхней.

- [Jean & Seo](https://doi.org/10.61091/cn235-03)

1. Необходимы тройное открытое покрытие и тройное различение всех целей. Старый заряд на выбранных клетках переносится на все центры окна 5×5.
2. Независимый перебор всех 2²⁵ масок даёт минимум 691 140 на 8 768 639 допустимых масках. Девять окон объединяются в 7×7, а общие полосы получают противоположные переносы.
3. Проверяются все 315 исходных недостаточных состояний и 281 600 дополнений активных полос. Точный минимум 2 179 764 достигает нужного глобального заряда; суммирование даёт 4/9.
4. В периоде 6×6 выбраны 16 клеток. 36 целей и 864 близкие пары проходят буквальные проверки; более далёкие пары имеют непересекающиеся сигнатуры.

Формальная проверка приостановлена.

## Error-correcting open-locating domination on the king grid

On the infinite king grid each detector sees eight neighboring cells, not itself. Detect and uniquely locate a target despite one false or missing report. Minimize detector density.

The minimum is 4/9, raising Jean and Seo’s 5/12 lower bound to the known upper bound.

The exact unrestricted minimum is 4/9.

Границы / Bounds: 4/9, 4/9

Jean and Seo gave [5/12, 4/9]. We established a matching lower bound.

- [Jean & Seo](https://doi.org/10.61091/cn235-03)

1. Triple open coverage and triple separation are required. The old selected-root charge is transferred to all 5×5 centers.
2. Independent enumeration of all 2²⁵ masks gives minimum 691,140 on 8,768,639 admitted masks. Nine windows join into 7×7, with opposite transfers on overlaps.
3. All 315 initially deficient states and 281,600 active-strip completions are checked. Exact minimum 2,179,764 yields global density 4/9 by summation.
4. A 6×6 period selects 16 cells; literal checks cover 36 targets and 864 close pairs. Distant pairs have disjoint signatures.

Formal verification is paused.
