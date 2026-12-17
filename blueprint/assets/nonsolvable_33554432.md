# Nonsolvable group counts between orders 16777216 and 33554432

The [exact computation](nonsolvable_33554432.py) bounds the total number of
nonsolvable groups of orders $2^{24}<n<2^{25}$ by $2^{841}$. It checks
376,047 candidate orders. The Higman lower bound for $g(2^{25})$ with
quotient dimension sixteen and Frattini dimension nine exceeds
$2^{890}$.

## Solvable radical and socle

Use the [preceding recurrence](nonsolvable_16777216.md).
Taking an elementary abelian minimal normal subgroup in the
solvable radical leaves a nonsolvable quotient of order below
$2^{24}$. For a radical-free group with socle $S$, count subgroups
of each permissible order $i$ in $\operatorname{Out}(S)$ by
$|\operatorname{Out}(S)|^{\Omega(i)}$, where $\Omega$ counts
prime factors with multiplicity.

There are eighteen additional simple types below $2^{25}$.
[Breuer's simple groups by order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

| Simple group | Order | Outer order |
| --- | ---: | ---: |
| Tits group | 17971200 | 2 |
| $L_2(331)$ | 18132180 | 2 |
| $L_2(337)$ | 19136208 | 2 |
| $A_{11}$ | 19958400 | 2 |
| $L_2(343)$ | 20176632 | 6 |
| $L_2(347)$ | 20890788 | 2 |
| $L_2(349)$ | 21254100 | 2 |
| $L_2(353)$ | 21993312 | 2 |
| $L_2(359)$ | 23133960 | 2 |
| $L_2(361)$ | 23522760 | 4 |
| $L_2(367)$ | 24715248 | 2 |
| $L_2(373)$ | 25947372 | 2 |
| $L_2(379)$ | 27219780 | 2 |
| $L_2(383)$ | 28090752 | 2 |
| $L_2(389)$ | 29431740 | 2 |
| $L_2(397)$ | 31285188 | 2 |
| $L_2(401)$ | 32240400 | 2 |
| $\operatorname{Sz}(32)$ | 32537600 | 5 |

The enumeration gives 128 simple types, 216 two-factor socles,
37 three-factor socles, and one four-factor socle, $A_5^4$.
The next four-factor order is at least $60^3\cdot168>2^{25}$.
The computation retains each socle type, including distinct types
of the same order.

## Refined orders

The generic estimate exceeds the Higman bound at thirteen
orders. The computation separately refines order 19267584 to
reduce the cumulative sum. The refined orders are listed
with the argument used.

| Order | Count |
| ---: | --- |
| 17694720 | Fixed radical-free quotient |
| 19267584 | Fixed radical-free quotient |
| 19660800 | Fixed radical-free quotient |
| 21626880 | Fixed radical-free quotient |
| 22020096 | Short presentation |
| 23592960 | Short presentation |
| 24772608 | Fixed radical-free quotient |
| 25559040 | Fixed radical-free quotient |
| 27525120 | Fixed radical-free quotient |
| 29491200 | Fixed radical-free quotient |
| 30277632 | Fixed radical-free quotient |
| 31457280 | Short presentation |
| 33030144 | Short presentation |
| 33423360 | Fixed radical-free quotient |

The [fixed-quotient recurrence](fixed_radical_quotient.md)
bounds the number of types with a fixed quotient $Q$ by the
solvable radical. For each compatible quotient order,
multiply by the number of possible types of $Q$ and sum.
Use the upper bounds from the radical-free table, with the
explicit multiplicities from the fixed-quotient proof at
order 29491200. This last order admits quotients with socle
$A_5^2$, which the same recurrence covers.

For the four short-presentation orders, the computation checks that
no product of two simple orders divides the group order,
then computes all possible almost-simple quotient orders.
The quotient types, presentations and markings are the
same as at half each order. Pure radical rank bounds
include the table for order $2^{19}$. For the mixed
radicals use the smaller of the prior group-count bound
and the dedicated bound when available at orders 98304
and 196608.
[Previous presentation bounds](nonsolvable_16777216.md) ·
[Order $2^{19}$ rank bounds](order_1572864.md) ·
[Order 98304](order_98304.md) · [Order 196608](order_196608.md)

Every refined count is below $2^{838}$. The exact aggregate
is below $2^{841}$. Multiplying the aggregate by $2^{49}$
still gives a strict comparison with the Higman lower bound.

~~~sh
python3 -B nonsolvable_33554432.py
~~~
