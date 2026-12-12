# Identifying codes on the truncated trihexagonal lattice

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Идентифицирующие коды на усечённой тригексагональной решётке

Рассмотрим бесконечную решётку из квадратов, шестиугольников и двенадцатиугольников. Нужно отметить вершины так, чтобы у каждой вершины был непустой и уникальный набор отметок среди неё самой и соседей. Как мала может быть плотность, если периодичность не требуется?

По сравнению с прежней опубликованной оценкой мы усиливаем нижнюю границу; верхняя конструкция также уточнена в ходе исследований. Точный минимум пока неизвестен.

Нижняя граница усилена до 43,03775938603428%, верхняя остаётся 83/192. Доказательство использует совместный учёт локальных зарядов и переход к бесконечной решётке.

Границы / Bounds: 288502855693674088742826697/670348224000000000000000000, 83/192

Kawakami 1 декабря сообщил интервал [107803/250560, 83/192]. Верхняя конструкция воспроизведена независимо. В нашей статье от 29 ноября использовался интервал [3560438128069/8276688000000, 45/104].

- [Каваками — 01.12.2026](https://doi.org/10.5281/zenodo.24712762)

1. Фиксируется точный исходный граф 4.6.12 и условие различения всех вершин по замкнутым окрестностям, без ограничения периодом.
2. Нижняя оценка строится через конечные локальные заряды и совместные переносы. Доказательство должно охватывать не только сохранённые низкие состояния, но и весь дополнительно допустимый домен.
3. Глобальный аргумент переносит локальную оценку на нижнюю предельную плотность графовых шаров с любым центром. Нижняя оценка воспроизведена вычислительно; полная независимая научная проверка не завершена.
4. Итог L≈43,0377593860%, U=83/192. В формализацию передано утверждение о нижней оценке, а не недоказанная точная плотность.

Численный поиск остановлен. Продолжается формализация именно доказанной нижней оценки, не точного минимума.

## Identifying codes on the truncated trihexagonal lattice

On the infinite tiling by squares, hexagons and dodecagons, mark vertices so each vertex has a nonempty, unique set of marks among itself and its neighbors. How small can the density be without requiring periodicity?

The research improves the lower bound in our earlier paper and retains a tighter upper construction. The exact optimum remains unknown.

The lower bound improved to 43.03775938603428%, with upper bound 83/192. The argument combines local charge conservation and an infinite-lattice transfer.

Границы / Bounds: 288502855693674088742826697/670348224000000000000000000, 83/192

Kawakami reported [107803/250560, 83/192] on 1 December. The upper construction was independently reproduced. Our 29 November paper used [3560438128069/8276688000000, 45/104].

- [Kawakami — 1 Dec 2026](https://doi.org/10.5281/zenodo.24712762)

1. Fix the original 4.6.12 graph and closed-neighborhood identification, without periodicity restriction.
2. The lower bound uses finite local charges and joint transfers; the argument must cover retained low states and the entire remaining admissible domain.
3. The global argument transfers the local bound to lower limiting density over graph balls at every center. The bound has been computationally reproductioned; full independent scientific review remains.
4. L≈43.0377593860%, U=83/192. The formalization target is the lower-bound theorem, not an unproved exact optimum.

Numerical search has stopped; formalization concerns the proved lower bound, not an exact optimum.
