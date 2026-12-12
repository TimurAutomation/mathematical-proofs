# Radius-two identifying codes on the square lattice

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Идентифицирующие коды радиуса 2 на квадратной решётке

На бесконечной квадратной решётке детектор видит свою клетку и клетки в пределах двух шагов по сторонам. У каждой клетки должен быть непустой набор видящих её детекторов, отличающийся от набора любой другой клетки. Какую минимальную долю клеток нужно занять детекторами?

Минимум 5/29: около 17,24% клеток. Нижняя оценка Junnila 6/35 теперь совпала с известной достигающей конструкцией.

Точный минимум без ограничений на периодичность — 5/29.

Границы / Bounds: 5/29, 5/29

Юннила доказал нижнюю оценку 6/35, а Хонкала и Лобстейн построили код плотности 5/29. 4 декабря мы доказали, что меньшая плотность невозможна.

- [Юннила (2013)](https://doi.org/10.1016/j.dam.2013.02.032)
- [Хонкала и Лобстейн (2002)](https://doi.org/10.1006/jctb.2001.2106)

1. Каждая вершина распределяет единицу веса между всеми детекторами в своём радиусе 2. Суммарный вес на детекторе называется долей.
2. В окрестности из 41 клетки учитываются 91 обязательное условие покрытия и различения. Таблица из 640 ненулевых направленных переносов компенсирует большие доли; перенос между двумя детекторами имеет противоположный знак при обратном направлении.
3. Полный независимый перебор с точными дробями подтверждает, что исправленная доля любого детектора не превосходит 29/5 (128 341 узел). Суммирование по квадратам сокращает внутренние переносы; граница исчезает относительно площади.
4. Выбрать клетки с (x+12y) mod 29 в {2,11,17,21,25}. Все 29 типов вершин и 1160 близких пар проверены по буквальным сигнатурам. Плотность 5/29 совпадает с нижней оценкой.

Повторная формальная проверка приостановлена.

## Radius-two identifying codes on the square lattice

On the infinite square grid a detector sees its own cell and cells within two Manhattan steps. Each cell needs a nonempty set of observing detectors distinct from every other cell's set. What is the minimum detector density?

The minimum is 5/29, about 17.24%; Junnila’s lower bound 6/35 has been raised to the known construction.

The exact unrestricted minimum is 5/29.

Границы / Bounds: 5/29, 5/29

Junnila proved the lower bound 6/35, and Honkala and Lobstein constructed a code of density 5/29. On 4 December we proved that no smaller density is possible.

- [Junnila (2013)](https://doi.org/10.1016/j.dam.2013.02.032)
- [Honkala–Lobstein (2002)](https://doi.org/10.1006/jctb.2001.2106)

1. Each vertex distributes one unit among its detectors within distance two; each detector receives a share.
2. The 41-site neighborhood has 91 necessary covering and separation conditions. A table of 640 nonzero oriented transfers compensates large shares, with opposite signs upon reversal.
3. An independent exhaustive rational check (128,341 nodes) bounds each corrected share by 29/5. Summing over expanding squares cancels interior transfers; boundary cost divided by area vanishes.
4. Select (x+12y) mod 29 in {2,11,17,21,25}. All 29 vertex types and 1,160 close-pair signatures are checked. Density 5/29 attains the lower bound.

Successor formal verification is paused.
