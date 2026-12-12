# Redundant open-locating domination on the king grid

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Избыточное открытое локализующее доминирование на королевской решётке

Выбираем детекторы на бесконечной шахматной доске. Каждый наблюдает восемь соседей, но не собственную клетку. После удаления любого одного детектора набор наблюдающих каждую клетку детекторов должен оставаться непустым и уникальным. Какова минимальная плотность?

Точная доля 1/3 вместо интервала [3/10,1/3].

Точный минимум без ограничений на периодичность — 1/3.

Границы / Bounds: 1/3, 1/3

В исходной задаче об удалении одного детектора были известны границы 3/10 и 1/3. Мы доказали оптимальность конструкции плотности 1/3.

- [Жан и Со (2026)](https://doi.org/10.61091/jcmcc128-24)

1. После удаления любого одного детектора сигнатуры должны оставаться непустыми и различными. Это эквивалентно двум попаданиям в каждую открытую окрестность и каждую симметрическую разность.
2. Объединяем девять прежних зарядов 5×5 в 7×7; добавляем знаковые разности общих полос. Они сокращаются при глобальном суммировании.
3. Полный низкий домен содержит 6038 масок. Все 39 506 активных ключей проверены во всех четырёх позициях и 128 дополнениях: 20 227 072 случаев. Точный минимум даёт нижнюю оценку 1/3.
4. Выбираем клетки x−y кратные трём. Три типа целей имеют 2,3,3 открытых детектора; 72 близких пары проходят проверку. Плотность 1/3 достижима.

Формальная проверка приостановлена.

## Redundant open-locating domination on the king grid

Select detectors on the infinite king grid. Each observes its eight neighbors, not itself. After any one detector is removed, each cell must still have a nonempty unique set of observing detectors. Minimize density.

The exact fraction is 1/3 instead of [3/10,1/3].

The exact unrestricted minimum is 1/3.

Границы / Bounds: 1/3, 1/3

The one-detector deletion problem had bounds 3/10 and 1/3. We proved optimality of the density-1/3 construction.

- [Jean–Seo (2026)](https://doi.org/10.61091/jcmcc128-24)

1. After deleting any one detector, signatures must remain distinct and nonempty. This requires two hits in each open neighborhood and symmetric difference.
2. Join nine old 5×5 charges into 7×7 and add signed overlapping-strip terms that telescope globally.
3. The full low domain has 6,038 masks. All 39,506 active keys are checked in four positions and 128 completions: 20,227,072 cases. The exact minimum gives 1/3.
4. Select x−y divisible by three. Three target types have 2,3,3 open detectors; 72 close-pair checks pass. Density 1/3 is attained.

Formal verification is paused.
