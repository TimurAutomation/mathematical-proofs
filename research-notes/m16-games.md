# Domination games on Sierpiński graphs

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Игры доминирования на графах Серпинского

Два игрока по очереди выбирают вершины графа Серпинского, каждый ход должен покрывать хотя бы одну ещё не покрытую вершину. Один игрок стремится закончить игру быстрее, другой — затянуть её. Сколько ходов при оптимальной игре, если в обычном варианте вершина покрывает себя и соседей, а в полном — только соседей, и первым может ходить любой игрок?

Установлены точные значения для нескольких семейств и стартов; для оставшейся игры полного доминирования второго игрока известны 28–29 ходов.

Для игры полного доминирования интервал [28,29] не изменился. Найдены новые допустимые продолжения стратегии и вспомогательные правила поддержки.

Продолжение задач Dravec и соавторов об обычной и полной игре доминирования на графах Серпинского.

- [Dravec et al.](https://doi.org/10.1017/S0004972726102159)

1. В рассматриваемой полной игре на S(4,3) один игрок минимизирует число ходов, другой максимизирует; первым ходит Сталлер. Остаются 28 или 29 ходов.
2. Для верхней оценки разделяют множество ещё не покрытых вершин на части и проверяют допустимые физические ответы. Сравнение с усиленной игрой корректно только при включении всех исходных ходов.
3. Для нижней оценки каждой возможной физической атаке сопоставляется доказанный остающийся трудный набор; их объединение должно выдерживать все допустимые ответы. Это даёт точное правило построения сертификатов.
4. Новые вспомогательные правила не изменили интервал 28–29 ходов. Чтобы получить точное значение, необходимо доказать одну из двух границ.

Игра полного доминирования на исследуемом графе S₄³

| Нижняя | Верхняя | Состояние |
| --- | --- | --- |
| 28 | 29 | Открыто |

Нужно решить, какой из двух оставшихся пределов достигается.

### Точные игры доминирования на графах Серпинского уровня 2

Два игрока по очереди выбирают вершины графа Серпинского, каждый ход должен покрывать хотя бы одну ещё не покрытую вершину. Один игрок стремится закончить игру быстрее, другой — затянуть её. Сколько ходов при оптимальной игре, если в обычном варианте вершина покрывает себя и соседей, а в полном — только соседей, и первым может ходить любой игрок?

Для всех p≥3 обычная игра при обоих первых игроках равна 2p−2, полная — 2p−1.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Все четыре точных игровых числа на S₃³

Два игрока по очереди выбирают вершины графа Серпинского, каждый ход должен покрывать хотя бы одну ещё не покрытую вершину. Один игрок стремится закончить игру быстрее, другой — затянуть её. Сколько ходов при оптимальной игре, если в обычном варианте вершина покрывает себя и соседей, а в полном — только соседей, и первым может ходить любой игрок?

Обычная игра при старте Доминатора/Сталлера: 12/11; полная: 15/15.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

### Точные числа обычной игры на S₄³

Два игрока по очереди выбирают вершины графа Серпинского, каждый ход должен покрывать хотя бы одну ещё не покрытую вершину. Один игрок стремится закончить игру быстрее, другой — затянуть её. Сколько ходов при оптимальной игре, если в обычном варианте вершина покрывает себя и соседей, а в полном — только соседей, и первым может ходить любой игрок?

Первым ходит Доминатор: 24; Сталлер: 23. Значения полной игры не утверждаются.

Для указанной области получено рабочее доказательство; за её пределами задачи отдельные.

## Domination games on Sierpiński graphs

Two players alternately select vertices of a Sierpiński graph, each move covering at least one previously uncovered vertex. One minimizes moves and the other maximizes them. Determine optimal lengths for ordinary domination (self and neighbors) and total domination (neighbors only), with either starting player.

Exact values for several families and starts; a remaining total domination game has interval 28–29 moves.

The total-domination game interval [28,29] is unchanged. New admissible strategy continuations and auxiliary support rules were obtained.

This continues the questions of Dravec et al. on ordinary and total domination games on Sierpiński graphs.

- [Dravec et al.](https://doi.org/10.1017/S0004972726102159)

1. In the total domination game on S(4,3), one player minimizes moves and the other maximizes, with Staller starting. The value is 28 or 29.
2. For upper bounds, partition uncovered vertices and check legal physical replies. The refined comparison game must retain every original move.
3. For lower bounds, assign a certified surviving hard core to each physical attack; their union must survive every legal reply. This gives an exact certificate construction rule.
4. The new auxiliary rules do not change the interval of 28–29 moves. The exact value requires settling one of the two bounds.

Total-domination game on the studied S₄³ graph

| Lower | Upper | Status |
| --- | --- | --- |
| 28 | 29 | Open |

Determine which of the two remaining endpoints is attained.

### Exact Sierpinski games at level two

Two players alternately select vertices of a Sierpiński graph, each move covering at least one previously uncovered vertex. One minimizes moves and the other maximizes them. Determine optimal lengths for ordinary domination (self and neighbors) and total domination (neighbors only), with either starting player.

For every p≥3, both ordinary starts equal 2p−2 and both total starts equal 2p−1.

The stated scope has a working proof; claims outside that scope are separate.

### All four exact game values on S₃³

Two players alternately select vertices of a Sierpiński graph, each move covering at least one previously uncovered vertex. One minimizes moves and the other maximizes them. Determine optimal lengths for ordinary domination (self and neighbors) and total domination (neighbors only), with either starting player.

Ordinary Dominator/Staller starts 12/11; total starts 15/15.

The stated scope has a working proof; claims outside that scope are separate.

### Exact ordinary game values on S₄³

Two players alternately select vertices of a Sierpiński graph, each move covering at least one previously uncovered vertex. One minimizes moves and the other maximizes them. Determine optimal lengths for ordinary domination (self and neighbors) and total domination (neighbors only), with either starting player.

Dominator starts: 24; Staller starts: 23. Total-game values are not asserted.

The stated scope has a working proof; claims outside that scope are separate.
