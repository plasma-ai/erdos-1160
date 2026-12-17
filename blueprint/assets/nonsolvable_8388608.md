# Nonsolvable group counts through order 8388607

The [exact computation](nonsolvable_8388608.py) bounds the total number of
nonsolvable groups of orders $2^{22}<n<2^{23}$ by $2^{660}$. It checks
94,010 candidate orders. The Higman lower bound for $g(2^{23})$ with
quotient dimension fifteen and Frattini dimension eight exceeds
$2^{674}$.

## Solvable radical and socle

Use the [preceding recurrence](nonsolvable_4194304.md). A nonsolvable group
with nontrivial solvable radical has an elementary abelian minimal
normal subgroup inside its radical. The nonsolvable quotient by that
subgroup has order below $2^{22}$. Apply the preceding count and the
elementary abelian extension bound. For a radical-free group with
socle $S$, use its embedding in $\operatorname{Aut}(S)$. The number of
subgroups of order $i$ of $\operatorname{Out}(S)$ is at most
$|\operatorname{Out}(S)|^{\Omega(i)}$, where $\Omega(i)$ counts prime factors
with multiplicity.

There are fourteen additional simple types below $2^{23}$.
[Breuer's simple groups by order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

| Simple group | Order | Outer order |
| --- | ---: | ---: |
| $G_2(3)$ | 4245696 | 2 |
| $S_4(5)$ | 4680000 | 2 |
| $L_2(211)$ | 4696860 | 2 |
| $U_3(8)$ | 5515776 | 18 |
| $L_2(223)$ | 5544672 | 2 |
| $U_3(7)$ | 5663616 | 2 |
| $L_2(227)$ | 5848428 | 2 |
| $L_2(229)$ | 6004380 | 2 |
| $L_4(3)$ | 6065280 | 4 |
| $L_2(233)$ | 6324552 | 2 |
| $L_2(239)$ | 6825840 | 2 |
| $L_2(241)$ | 6998640 | 2 |
| $L_2(243)$ | 7174332 | 10 |
| $L_2(251)$ | 7906500 | 2 |

Four simple factors have order at least $60^4>2^{23}$. Enumerating
products gives 117 two-factor socles and twelve three-factor socles.
The four new triple types are $L_2(7)^3$,
$A_5\times L_2(7)\times L_2(8)$,
$A_5\times L_2(7)\times L_2(11)$, and $A_5\times A_6^2$. Their
outer orders are 48, 12, 8, and 64 respectively. The computation tracks
each simple type separately, including those with identical order.

## Exceptional orders

The six generic failures occur at twice the six exceptional orders
for the previous comparison. The computation checks that no product
of two simple orders divides any of the six orders and computes
all possible radical-free quotient orders. The same quotient types
and presentations apply as in the [previous comparison](nonsolvable_4194304.md),
with the radical orders doubled.

| Order | Possible quotient orders | Nonsolvable upper bound |
| ---: | --- | ---: |
| 4915200 | 60, 120 | $2^{653}$ |
| 5505024 | 168, 336 | $2^{437}$ |
| 5898240 | 60, 120, 360, 720, 1440 | $2^{651}$ |
| 6881280 | 60, 120, 168, 336 | $2^{531}$ |
| 7864320 | 60, 120 | $2^{582}$ |
| 8257536 | 168, 336, 504 | $2^{637}$ |

At order 4915200 the $S_5$ branch has a radical of order
$40960=5\cdot2^{13}$. Use the [cofactor-five bound](cofactors_5_9_27.md)
for the number of its isomorphism types. That bound treats normal
Sylow subgroups separately from the coset action with image of
order ten or twenty. The same unmarked $S_5$ presentation contributes
the multiplier $40960^{2\cdot14+4}$.

The exact sum including the refined estimates is below $2^{660}$.
The check also compares that sum times $2^{14}$ directly with the
Higman bound.

~~~sh
  python3 -B nonsolvable_8388608.py
~~~
