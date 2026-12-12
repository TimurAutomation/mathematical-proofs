# Identifying codes on the snub-square lattice

Author research note / Авторская научная заметка.
Published 2026-12-12. This note summarizes the mathematical result and argument; it is not an independent proof certification.

## Идентифицирующие коды на курносой квадратной решётке

Какую минимальную долю вершин бесконечной курносой квадратной решётки нужно отметить, чтобы набор отмеченных вершин в замкнутой окрестности (сама вершина и её соседи) был непустым и различным для каждой вершины?

В статье от 29 ноября были две разные границы. 9 декабря получено точное значение 9/28; теперь известен минимальный предел для произвольных кодов.

Совпадающие границы 9/28 сохранены. Все четыре конечных математических обязательства прошли локальную проверку; собран безусловный исходный текст теоремы.

Границы / Bounds: 9/28, 9/28

Сампайо (19 ноября) получил границы 2/7 и 9/28. Наша статья 29 ноября дала более сильную нижнюю оценку; позднее в Sniper появилась ещё более сильная. 9 декабря мы доказали равенство границ.

- [Сампайо — 19.11.2026](https://arxiv.org/abs/2610.32192v4)
- [Sniper](https://github.com/FlareZ123/sniper/blob/cf8135f76225bfad020b773216a2ae9619a85941/im-results/patch21-certificate-agent30.md)

1. Любой идентифицирующий код обязан попадать в каждую замкнутую окрестность и симметрическую разность пересекающихся окрестностей. На физическом участке из 45 вершин получаются 165 обязательных условий.
2. Исходный заряд записан через число выбранных вершин и разности таблиц, связанные автоморфизмами решётки. 27 660 точных рациональных поправок к ценам повышают минимум до нужного порога.
3. Независимый проверяющий алгоритм перепроверяет все 122 255 сохранённых слов; для пропущенных слов полный сертификат неблагоприятных ключей гарантирует тот же порог. При суммировании по растущим областям переносы сокращаются.
4. Получается универсальная нижняя оценка 9/28; известная достигающая конструкция даёт верхнюю. Результат авторский, включая непериодические коды.

Математический минимум установлен; готовится полная формальная проверка доказательства.

## Identifying codes on the snub-square lattice

What is the minimum density of marked vertices in the infinite snub-square grid such that every vertex has a nonempty, distinct set of marked vertices in its closed neighborhood (itself and its neighbors)?

The November 29 paper had distinct bounds. On December 9 the exact value 9/28 was obtained for arbitrary codes.

The matching value 9/28 is retained. All four finite mathematical obligations passed computational checks; an unconditional theorem source was assembled.

Границы / Bounds: 9/28, 9/28

Sampaio (19 November) obtained bounds 2/7 and 9/28. Our 29 November paper strengthened the lower bound; a stronger one later appeared in Sniper. On 9 December we established equality.

- [Sampaio — 19 Nov 2026](https://arxiv.org/abs/2610.32192v4)
- [Sniper](https://github.com/FlareZ123/sniper/blob/cf8135f76225bfad020b773216a2ae9619a85941/im-results/patch21-certificate-agent30.md)

1. Every identifying code hits closed neighborhoods and intersecting-neighborhood symmetric differences. A physical 45-site chart gives 165 necessary conditions.
2. Express base charge through population and differences of tables related by graph automorphisms. 27,660 exact rational price corrections raise the minimum to the required threshold.
3. An independent checker verifies all 122,255 retained words. A complete adverse-key certificate covers omitted words. Transfers telescope over growing regions.
4. This gives the universal lower bound 9/28, matched by the attaining construction. The author result includes aperiodic codes.

The mathematical optimum is established; full formal verification of the proof remains.
