# Error-detecting open-locating domination on the king grid

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Обнаружение ошибок в открытых локализующих множествах королевской решётки

Детектор на бесконечной шахматной доске наблюдает восемь соседних клеток, но не свою. Даже если одно сообщение о цели потеряно, цель должна быть обнаружена и её положение однозначно установлено. Какова минимальная доля детекторов?

Минимум 14/33. Наши границы сошлись после улучшения прежнего интервала Цудзимуры; конструкция занимает 28 из 66 классов.

Точный минимум без ограничений на периодичность — 14/33.

Границы / Bounds: 14/33, 14/33

Цудзимура получил интервал [790043/1920000, 13/30]. Мы улучшили обе границы: сначала построили код меньшей плотности, затем доказали его оптимальность.

- [Tsujimura](https://doi.org/10.5281/zenodo.23978917)

1. При одном пропущенном сигнале каждый открытый набор соседей должен содержать минимум два детектора; у любой пары направленная разность хотя бы в одну сторону имеет размер ≥2.
2. Первый сертификат даёт точный заряд для всех допустимых окон 5×5. Второй объединяет девять таких окон и добавляет разности цен общих полос 6×7.
3. Проверяются все потенциально недостаточные окна и все дополнения активных ключей, а не выборка периодов. В глобальной сумме соседние полосы сокращаются, давая нижнюю оценку 14/33.
4. Период (66,0),(43,1) с 28 выбранными классами даёт 14/33. Независимая проверка всех 66 целей и 1584 близких пар подтверждает исходное свойство.

Формальная проверка приостановлена.

## Error-detecting open-locating domination on the king grid

A detector on the infinite king grid observes its eight neighbors, not itself. Even if one target report is lost, the target must be detected and uniquely located. What is the minimum detector density?

The minimum is 14/33, closing Tsujimura’s interval; a construction uses 28 of 66 classes.

The exact unrestricted minimum is 14/33.

Границы / Bounds: 14/33, 14/33

Tsujimura gave [790043/1920000, 13/30]. We improved both endpoints, constructing a sparser code and proving its optimality.

- [Tsujimura](https://doi.org/10.5281/zenodo.23978917)

1. With one missing report, each open signature has at least two detectors and at least one directed difference of every pair has size ≥2.
2. The first exact certificate prices every admissible 5×5 window. The second joins nine windows and adds differences of prices on overlapping 6×7 strips.
3. All potentially deficient windows and completions of active keys are checked, rather than sampled periods. Interior strip terms telescope, giving 14/33.
4. A period lattice (66,0),(43,1) with 28 selected classes attains 14/33. Independent literal checks cover 66 targets and 1,584 close pairs.

Formal verification is paused.
