# Error-correcting open-locating domination on the triangular lattice

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Исправление ошибок в открытых локализующих множествах треугольной решётки

На бесконечной треугольной решётке каждый детектор наблюдает шесть соседей, но не себя. Требуется определять положение цели даже при одном ошибочном сообщении: пропуске или ложном сигнале. Какова минимальная плотность детекторов?

Точный минимум 4/7 вместо прежнего интервала Jean и Seo [6/11,4/7].

Точный минимум без ограничений на периодичность — 4/7.

Границы / Bounds: 4/7, 4/7

В работе Jean и Seo установлены границы 6/11 и 4/7. Мы доказали, что верхняя граница достигает минимума.

- [Jean & Seo](https://doi.org/10.61091/cn235-03)

1. Для исправления одной ошибки сигнатуры открытых соседей должны содержать минимум три детектора и отличаться минимум в трёх позициях.
2. Каждая цель распределяет единицу между своими детекторами. Точная таблица переносов между перекрывающимися окрестностями меняет локальные доли, но не глобальную сумму.
3. Независимая проверка 64 367 допустимых масок и 107 520 обратных переносов даёт исправленный заряд не ниже −14 700 000 при масштабе 8 400 000. Отсюда плотность ≥4/7.
4. Схема (x−2y) mod 7 в {0,1,2,4} проходит исходные проверки покрытия и различения всех семи типов целей. Нижняя и верхняя оценки равны.

Формальный пакет Lean and comparison checks проверен; оформление статьи не подтверждено.

## Error-correcting open-locating domination on the triangular lattice

On the infinite triangular grid each detector observes its six neighbors, not itself. Locate a target despite one erroneous report, whether missing or false. What is the minimum density?

The minimum is 4/7, closing Jean and Seo’s interval [6/11,4/7].

The exact unrestricted minimum is 4/7.

Границы / Bounds: 4/7, 4/7

Jean and Seo established bounds 6/11 and 4/7. We proved the upper bound is optimal.

- [Jean & Seo](https://doi.org/10.61091/cn235-03)

1. Correcting one error requires open signatures of size at least three and symmetric differences of size at least three.
2. Each target distributes one unit among detectors. Exact overlap transfers modify local shares without changing their global sum.
3. Independent checks of 64,367 admitted masks and 107,520 reverse transfers give charge at least −14,700,000 at scale 8,400,000, hence density ≥4/7.
4. Select (x−2y) mod 7 in {0,1,2,4}. Literal coverage and separation for all seven target types establish the matching upper bound.

The formal package is verified; manuscript preparation has not been confirmed.
