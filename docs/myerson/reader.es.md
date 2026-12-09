# Cota exacta del soporte de matrices de permutación en matrices semimágicas sobre el cuerpo de tres elementos

> Resúmenes y enunciados · 1.0.3 · es
> Canonical research work: https://timurautomation.github.io/mathematical-proofs/myerson/
> Source commit: d5090e95d5479057b20c24ab39fd340489c92ac3
> This is a statement/overview reader, not a separate publication or the complete proof manuscript. Exact full TeX and PDF are linked below.

Author: Timur Bakhodirkhodzhaev · https://orcid.org/0009-0009-0068-8582

[Original reader source](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/d5090e95d5479057b20c24ab39fd340489c92ac3/translations/README.es.md)

## Resumen

Sea $\beta(A)$ el número mínimo de matrices de permutación distintas con coeficientes no nulos necesarias para representar una matriz semimágica A sobre el cuerpo de tres elementos $F_3$; todas las sumas de filas y columnas de A tienen un valor común.

Demostramos que, para todo entero $n\ge6$, el máximo $\beta(n,3)$ de $\beta(A)$ sobre las matrices de orden n es igual a $\lceil4n/3\rceil$.

Las matrices extremales explícitas proporcionan la cota inferior.

Para obtener la cota superior, transformamos las listas de matrices de permutación con signo en levantamientos enteros y luego en factores bipartitos con capacidades enteras.

El redondeo que conserva las categorías trata los casos elementales; en los demás casos, un corte deficitario restringe las filas repetidas y guía una construcción alternativa con signo.

El suplemento matemático adjunto demuestra los casos restantes de admisibilidad de cortes, incluidas las comprobaciones aritméticas acotadas para los subconjuntos pequeños excepcionales.

También obtenemos la cota de Myerson $\beta(A)\le\lceil 3n/2\rceil$ para todo orden entero positivo.

**Palabras clave:** matrices semimágicas; descomposición en matrices de permutación; cuerpos finitos; módulo 3; combinaciones lineales dispersas; problema de Myerson.



En los enunciados M(n)=β(n,3). Una línea es una fila o columna. Las listas con signo cuentan apariciones positivas y negativas de matrices de permutación. En los lemas 5–6 los presupuestos son enteros no negativos con P−Q ≡ s (mod 3), donde s es la suma común. La selección es binaria y nula en las celdas nulas de A (fraccionaria en el argumento de redondeo); dℓ cuenta las selecciones en la línea ℓ e yℓ las de residuo dos. Cada perfil U,V tiene igual masa total de filas y columnas. Definimos μ(0)=0, μ(1)=2, μ(2)=1 y tℓ=(suma de μ(Aᵢⱼ) en la línea ℓ + P−Q)/3. El lema 6 exige las hipótesis indicadas sobre filas marcadas, grados residuales y cotas de columna. Salvo indicación contraria, A es una matriz semimágica sobre F₃. Para una permutación σ, Pσ tiene un uno en la celda (i,σ(i)) y ceros en las demás. P y Q cuentan las apariciones positivas y negativas, respectivamente.

## Resultados

### 1. Teorema — soporte máximo exacto sobre F₃

[Página del artículo 1](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=1)

Para todo entero $n\ge6$,


$$
M(n)=\beta(n,3)=\left\lceil \frac{4n}{3}\right\rceil.
$$

[`Myerson.exact_support`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactSupportSolutionDev.lean#L6) — Teorema exacto configurado para la verificación independiente con Comparator (exportación aceptada de la prueba).

### 2. Lema — representación con signo

[Página del artículo 2](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=2)

Para enteros no negativos $P,Q$, existe una representación con exactamente $P$ apariciones positivas y $Q$ negativas de matrices de permutación si y solo si existen matrices enteras no negativas $p,q$ con sumas constantes enteras de filas y columnas, respectivamente $P,Q$, y $p-q\equiv A\pmod3$. La longitud mínima de una lista con signo es $\beta(A)$.

[`signed_lift_iff`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L548) · [`signed_to_field_support`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L1876) — Levantamiento entero y conversión de listas con signo a soporte sobre el cuerpo (la conversión inversa está en el artículo).

### 3. Lema — redondeo por categorías

[Página del artículo 3](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=3)

Supongamos que $x_{ij}\in[0,1]$ son racionales, que sus sumas de filas y columnas son enteras y que cada celda pertenece a una de un número finito de categorías. Existe una matriz binaria $X$ con las mismas sumas de filas y columnas, de modo que cada subtotal de categoría en cada fila y columna es el suelo o el techo de su subtotal fraccionario. Una celda con $x_{ij}=0$ o $1$ conserva ese valor.

[`category_round`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L852) — Declaración del export aceptado; no necesariamente un objetivo de verificación separado

### 4. Lema — suma común nula

[Página del artículo 4](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=4)

Si la suma común es cero, entonces $\beta(A)\le2\left\lceil 2n/3\right\rceil$.

[`zero_lift`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L440) — Declaración del export aceptado; no necesariamente un objetivo de verificación separado

### 5. Lema — perfil exacto de reparación

[Página del artículo 4](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=4)

Las listas con signo de longitudes $P,Q$ existen si y solo si existen la selección descrita anteriormente y perfiles enteros no negativos de filas y columnas $U,V$, equilibrados cada uno por separado entre filas y columnas, que satisfacen


$$
d_\ell=t_\ell+V_\ell-U_\ell,\qquad
 y_\ell\le P-t_\ell-2U_\ell-V_\ell .\tag{1}
$$

[`exact_profile_iff_signed`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L2106) — Fuente relacionada; no es una declaración del export aceptado

### 6. Lema — completado de filas repetidas

[Página del artículo 5](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=5)

Supongamos que $h>0$ filas comparten la misma palabra sin entradas nulas, igual a dos en un conjunto de columnas $C$ y a uno en su complemento. Fijemos perfiles de reparación enteros equilibrados con reparaciones nulas en esas $h$ filas. Supongamos que las filas marcadas (las demás) tienen selecciones fraccionarias que cumplen sus restricciones de fila, y sea $D_j$ el grado de selección restante de la columna tras restar sus contribuciones del grado requerido en (1). Si $0\le D_j\le h$, las selecciones marcadas junto con las cargas restantes de residuo dos respetan las cotas de columna, y


$$
\sum_{j\in C}D_j\le h(P-t_R),
$$


donde $t_R$ es el objetivo común de las filas repetidas, entonces existe una representación con signo con los presupuestos prescritos.

[`complete_scaled`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/UniformCompletionDev.lean#L112) — Completación escalada para suma común uno; el artículo enuncia la versión racional general.

### 7. Proposición — testigos de la cota inferior exacta

[Página del artículo 5](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=5)

Para todo $n\ge6$ existe una matriz semimágica con $\beta(A)\ge\left\lceil 4n/3\right\rceil$.

[`field_lower`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L7546) · [`lower_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L768) — Cota inferior sobre el cuerpo y testigos para listas con signo.

### 8. Lema — dos emparejamientos

[Página del artículo 7](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=7)

Supongamos $n\ge4$ y suma común uno. Existen permutaciones $\sigma,\tau$ tales que $W=P_\sigma+P_\tau$, como matriz entera, satisface $W_{ij}\le1$ en las celdas de residuo dos. Si $W_{ij}>0$ en una celda nula, tanto su fila como su columna contienen otro cero.

[`allowed_matching`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L7116) · [`second_matching`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L47) — Primer y segundo emparejamiento, respectivamente.

### 9. Proposición — cota superior en la clase de residuo uno

[Página del artículo 7](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=7)

Si $n=3m+1$ con $m\ge2$, entonces toda matriz semimágica $A$ satisface $\beta(A)\le4m+2$.

[`modOne_within`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L467) · [`sharp_modOne`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L502) — Cota superior completa con signo y resultado sobre el cuerpo.

### 10. Lema — orden 3m+2

[Página del artículo 8](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=8)

Para $m\ge2$, toda matriz semimágica de orden $3m+2$ admite una lista con signo de longitud a lo sumo $4m+3$.

[`sharp_modTwo`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L511) · [`sharp_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/FinalDev.lean#L772) — Cota completa sobre el cuerpo; conversión a listas con signo mediante el lema 2.

### 11. Lema — orden divisible por tres, suma común uno

[Página del artículo 9](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=9)

Para $m\ge2$, toda matriz de orden $3m$ cuya suma común sea uno admite una representación con signo de longitud a lo sumo $4m$.

[`global_sharp`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactGlobalDev.lean#L61) · [`backward_one_complete`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactGlobalDev.lean#L56) · [`signed_or_directional_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/SmallDirectionalDev.lean#L94) — Resultado global completo, caso inverso final y reducción inicial; el lema 2 convierte la cota sobre el cuerpo en una lista con signo.

### 12. Corolario — cota de Myerson en todos los órdenes positivos

[Página del artículo 11](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf#page=11)

Para todo entero positivo $n$ y toda matriz semimágica $A$ de orden $n$ sobre $\mathbb{F}_3$, se cumple $\beta(A)\le\left\lceil 3n/2\right\rceil$.

[`myerson_upper`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L1921) — Fuente relacionada; no es una declaración del export aceptado

Este trabajo se realizó con ayuda sustancial de GPT-6.2.

## Original manuscript / evidence

- [article_source · en](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.tex)
- [article_source · ru](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.tex)
- [supplement_source · en](https://timurautomation.github.io/mathematical-proofs/myerson/Supplement.en.tex)
- [supplement_source · ru](https://timurautomation.github.io/mathematical-proofs/myerson/Supplement.ru.tex)
- [article · en](https://timurautomation.github.io/mathematical-proofs/myerson/Article.en.pdf)
- [article · ru](https://timurautomation.github.io/mathematical-proofs/myerson/Article.ru.pdf)
- [supplement · en](https://timurautomation.github.io/mathematical-proofs/myerson/Supplement.en.pdf)
- [supplement · ru](https://timurautomation.github.io/mathematical-proofs/myerson/Supplement.ru.pdf)
- [Exact release](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/tag/v1.0.3)
- [Verification](https://timurautomation.github.io/mathematical-proofs/es/myerson/#verification)

## References (original bibliography)

- G. Myerson, third question in Open problems which might benefit from computational experiments, MathOverflow, 11 August 2025. <https://mathoverflow.net/a/499014>
- D. B. Leep and G. Myerson, Marriage, Magic, and Solitaire, American Mathematical Monthly 106 (1999), 419–429. <https://doi.org/10.2307/2589146>
- A. A. Sagle, A Relationship between Semi-Magic Squares and Permutation Matrices, American Mathematical Monthly 64 (1957), 658–659. <https://doi.org/10.2307/2309964>
- R. A. Brualdi and S. A. Meyer, A Gale–Berlekamp permutation-switching problem, European Journal of Combinatorics 44 (2015), 43–56. <https://doi.org/10.1016/j.ejc.2014.09.005>
- R. A. Brualdi and S. A. Meyer, Combinatorial properties of integer matrices and integer matrices mod k, Linear and Multilinear Algebra 66 (2018), 1380–1402. <https://doi.org/10.1080/03081087.2017.1356260>
- R. A. Brualdi and S. A. Meyer, Corrigendum: Combinatorial properties of integer matrices and integer matrices mod k, Linear and Multilinear Algebra 67 (2019), 647–648 (online 2 November 2018). <https://doi.org/10.1080/03081087.2018.1538314>
- A. E. Guterman, O. V. Markova and S. D. Sochnev, Algebra of semimagic matrices and its length, J. Math. Sci. (N. Y.) 199 (2014), 400–413; Russian original, Zap. Nauchn. Sem. POMI 419 (2013), 52–76. <https://doi.org/10.1007/s10958-014-1868-1>
- R. A. Brualdi and G. Dahl, Alternating sign matrices, extensions and related cones, Advances in Applied Mathematics 86 (2017), 19–49. <https://doi.org/10.1016/j.aam.2016.12.001>
- M. Öztürk, Permutation length of semimagic matrices modulo m, preprint, 6 December 2026. <https://github.com/MstfOztrk/semimagic-permutation-length/blob/a954850fea6d870bb708b9d26279303ad5613295/paper/semimagic-permutation-length-en.pdf>
