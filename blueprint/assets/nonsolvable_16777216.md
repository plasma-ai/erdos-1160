# Nonsolvable group counts through order 16777215

The [exact computation](nonsolvable_16777216.py) bounds the total number of
nonsolvable groups of orders $2^{23}<n<2^{24}$ by $2^{763}$. It checks
188,022 candidate orders. The Higman lower bound for $g(2^{24})$ with
quotient dimension fifteen and Frattini dimension nine exceeds
$2^{777}$.

## Solvable radical and socle

Use the [preceding recurrence](nonsolvable_8388608.md). If a nonsolvable
group has a nontrivial solvable radical, take an elementary abelian
minimal normal subgroup inside that radical. The nonsolvable quotient
has order below $2^{23}$, so its group count is covered by the prior
bound. For radical-free groups the method embeds the group into
$\operatorname{Aut}(S)$ for its socle $S$ and bounds the number of
order-$i$ subgroups of $\operatorname{Out}(S)$ by
$|\operatorname{Out}(S)|^{\Omega(i)}$.

There are eighteen additional simple types below $2^{24}$.
[Breuer's simple groups by order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

| Simple group | Order | Outer order |
| --- | ---: | ---: |
| $L_2(257)$ | 8487168 | 2 |
| $L_2(263)$ | 9095592 | 2 |
| $L_2(269)$ | 9732420 | 2 |
| $L_2(271)$ | 9951120 | 2 |
| $L_5(2)$ | 9999360 | 2 |
| $M_{23}$ | 10200960 | 1 |
| $L_2(277)$ | 10626828 | 2 |
| $L_2(281)$ | 11093880 | 2 |
| $L_2(283)$ | 11332452 | 2 |
| $L_2(289)$ | 12068640 | 4 |
| $L_2(293)$ | 12576732 | 2 |
| $U_5(2)$ | 13685760 | 2 |
| $L_2(307)$ | 14467068 | 2 |
| $L_2(311)$ | 15039960 | 2 |
| $L_2(313)$ | 15331992 | 2 |
| $L_2(317)$ | 15927348 | 2 |
| $L_3(8)$ | 16482816 | 6 |
| $L_2(256)$ | 16776960 | 8 |

There are 110 simple types, 163 two-factor socles, 22 triple socles,
and one four-factor socle, $A_5^4$ of order $12960000$ with outer order
$2^4\cdot4!=384$. Every other four-factor product has order at least
$60^3\cdot168>2^{24}$, and five factors have order at least $60^5$.
The computation tracks the distinct socles of the same order separately.

## Bounds using quotient presentations

Nine orders fail the generic Higman comparison. The computation also
refines order 15138816 to reduce the cumulative sum. For each of these
ten orders it checks that no product of two simple orders divides the
group order, so the quotients by the solvable radical are almost
simple. It then checks the possible quotient orders from the simple
orders and their possible outer indices.

| Group order | Possible quotient orders | Nonsolvable upper bound |
| ---: | --- | ---: |
| 8847360 | 60, 120, 360, 720, 1440 | $2^{582}$ |
| 9830400 | 60, 120 | $2^{758}$ |
| 10813440 | 60, 120, 660, 1320 | $2^{550}$ |
| 11010048 | 168, 336 | $2^{513}$ |
| 11796480 | 60, 120, 360, 720, 1440 | $2^{708}$ |
| 13762560 | 60, 120, 168, 336 | $2^{613}$ |
| 15138816 | 168, 336 | $2^{445}$ |
| 15728640 | 60, 120 | $2^{674}$ |
| 16515072 | 168, 336, 504 | $2^{727}$ |
| 16711680 | 60, 120, 4080, 8160, 16320 | $2^{535}$ |

Use the [earlier extension count](nonsolvable_4194304.md) with a
two-generator quotient presentation. For a radical $R$ of order $r$
with a generating set of size $d$, the unmarked factor for $v$ quotient
relators is at most $r^{2d+v}$. If a quotient generator has prime
order $\ell$ coprime to $r$ and its $\ell$-power relator is displayed,
choose a lift of order $\ell$ and conjugate its kernel action into
a fixed Sylow $\ell$-subgroup of $\operatorname{Aut}(R)$. Then use
the factor $|\operatorname{Aut}(R)|_\ell r^{d+v-1}$.

For a pure 2-group radical use the known type counts for each rank,
with the kernel rank table at order $2^{18}$ included. In the marked
case the automorphism factor is at most $|\operatorname{GL}(d,2)|_\ell$.
For mixed radicals write $r=\prod_p p^{a_p}$ and use $d\le\sum_p a_p$.
The Sylow $\ell$-subgroup of $\operatorname{Aut}(R)$ preserves some
Sylow $p$-subgroup $R_p$ for each $p$. The number of Sylow $p$-subgroups
divides $r$, so the automorphism action on that set has a fixed point.
The chosen subgroups generate $R$, since the order of their generated
subgroup is divisible by each $p^{a_p}$. Restriction on all the
$R_p$ is therefore injective, and the Frattini kernels of the
$\operatorname{Aut}(R_p)$ are $p$-groups. This gives the bound
$$
|\operatorname{Aut}(R)|_\ell\le
\prod_p|\operatorname{GL}(a_p,p)|_\ell.
$$
[Rank table at order $2^{18}$](order_786432.md)

The orders which double earlier exceptions use the same presentations,
apart from the $A_6$ branch at 11796480, where the product of the
standard generators gives an order-five mark and the presentation
has four relators. Use this mark also in the $A_6$ branch at 8847360.
At 8847360 and 16711680 the $A_5$ and $S_5$ branches both mark the
product of the standard generators of order five. At 10813440 mark
order three for $A_5$ and order five for $S_5$. At 15138816 mark order
seven for $L_2(7)$ and order three for $\operatorname{PGL}_2(7)$.
The $L_2(11)$ and $\operatorname{PGL}_2(11)$ branches have four and
five relators. The three $L_2(16)$ branches have four, four, and five.
Its outer group is cyclic, so there is one quotient type of each
listed order.
[ATLAS $A_5$ and $S_5$](https://brauer.maths.qmul.ac.uk/Atlas/alt/A5/A5.html#pres)
·
[ATLAS $A_6$ and its overgroups](https://brauer.maths.qmul.ac.uk/Atlas/alt/A6/A6.html#pres)
·
[ATLAS $L_2(7)$](https://brauer.maths.qmul.ac.uk/Atlas/lin/L27/L27.html#pres) ·
[ATLAS $L_2(11)$](https://brauer.maths.qmul.ac.uk/Atlas/lin/L211/#pres) ·
[ATLAS $L_2(16)$](https://brauer.maths.qmul.ac.uk/Atlas/lin/L216/#pres)

For mixed radical orders the computation uses the generic group bound
and takes the smaller bound when a dedicated one is available.
This includes the cofactor-five and cofactor-nine formulas and
the established bounds at orders 24576 and 49152.
[Cofactor five](cofactors_5_9_27.md) · [Cofactor nine](cofactors_15_45.md) ·
[Order 24576](order_24576.md) · [Order 49152](order_49152.md)

The exact sum including the refinements is below $2^{763}$. The
computation also checks that multiplying it by $2^{14}$ leaves it
strictly below the Higman lower bound.

~~~sh
python3 -B nonsolvable_16777216.py
~~~
