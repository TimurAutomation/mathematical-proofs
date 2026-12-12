# Error-detecting locating domination on the square lattice

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Локализующее доминирование с обнаружением ошибок на квадратной решётке

На квадратной решётке детекторы различают сигнал о цели в собственной клетке и в соседней по стороне клетке. Нужно различать положения цели даже при потере одного сообщения. Какова минимальная плотность детекторов при таком правиле?

Минимум 40/69. Улучшены обе исходные границы Цудзимуры [168/295,7/12].

Точный минимум без ограничений на периодичность — 40/69.

Границы / Bounds: 40/69, 40/69

В работе Цудзимуры исходный интервал — [168/295, 7/12]. Мы получили более плотную достигающую конструкцию и совпадающую нижнюю оценку.

- [Tsujimura](https://doi.org/10.5281/zenodo.23978919)

1. Исходное условие — различение при одном пропущенном сигнале в квадратной решётке с тернарными сообщениями. Прежний заряд на окне 5×5 имеет точную нижнюю границу.
2. Девять окон соединяются в 7×7. Новая таблица направленных разностей общих полос компенсирует недостаточный заряд, не меняя глобальной суммы.
3. Независимо проверены 749 718 низких масок и 52 421 120 физических дополнений активных ключей. Все прочие маски уже выше требуемого порога. Суммирование даёт 40/69.
4. Периоды (69,0),(36,1) с 40 выбранными классами достигают оценки. Проверены 69 типов цели и 1656 близких пар по исходным сообщениям.

Формальная проверка приостановлена.

## Error-detecting locating domination on the square lattice

On the square grid detectors distinguish a target at their own cell from one at a side-neighbor cell. Target positions must remain distinguishable after one missed report. What is the minimum detector density?

The minimum is 40/69, improving both endpoints of Tsujimura’s [168/295,7/12].

The exact unrestricted minimum is 40/69.

Границы / Bounds: 40/69, 40/69

Tsujimura gave [168/295, 7/12]. We obtained a better construction and a matching lower bound.

- [Tsujimura](https://doi.org/10.5281/zenodo.23978919)

1. The original ternary one-false-negative square-grid predicate is retained. The previous 5×5 charge has an exact lower bound.
2. Nine windows join into 7×7. New signed overlap-strip terms compensate deficient charge without changing the global sum.
3. Independent checks cover 749,718 low masks and 52,421,120 physical completions of active keys. All other masks already exceed the required threshold. Summation gives 40/69.
4. A period lattice (69,0),(36,1) selects 40 classes. Literal original reports for 69 targets and 1,656 close pairs verify the matching construction.

Formal verification is paused.
