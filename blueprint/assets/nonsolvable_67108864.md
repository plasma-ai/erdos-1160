# Nonsolvable group counts between orders 33554432 and 67108864

The [exact computation](nonsolvable_67108864.py) bounds the total number of
nonsolvable groups of orders $2^{25}<n<2^{26}$ by $2^{995}$. The Higman
lower bound for $g(2^{26})$ with quotient dimension seventeen and
Frattini dimension nine exceeds $2^{1010}$. In particular the subtotal
is less than $g(2^{26})/32768$.

## Solvable radical and socle

Apply the [preceding recurrence](nonsolvable_33554432.md). A group with
nontrivial solvable radical has an elementary abelian minimal normal
subgroup inside that radical. The quotient is nonsolvable and its order
is below $2^{25}$, so the preceding count applies. A group with trivial
solvable radical embeds in the automorphism group of its socle $S$.
The quotient by $S$ is a subgroup of $\operatorname{Out}(S)$. Bound
the number of subgroups of order $i$ there by
$|\operatorname{Out}(S)|^{\Omega(i)}$, where $\Omega(i)$ counts prime
factors with multiplicity.

There are twenty-two additional simple types below $2^{26}$.
The computation checks the $L_2(q)$ rows using the order
$q(q^2-1)/\gcd(2,q-1)$ and the outer order $\gcd(2,q-1)f$ for
$q=p^f$. The classification of finite simple groups gives the
complete list by order.
[Breuer's simple groups by order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

| Simple group | Order | Outer order |
| --- | ---: | ---: |
| $L_2(409)$ | 34208760 | 2 |
| $L_2(419)$ | 36779820 | 2 |
| $L_2(421)$ | 37309020 | 2 |
| $L_2(431)$ | 40031280 | 2 |
| $L_2(433)$ | 40591152 | 2 |
| $L_2(439)$ | 42302040 | 2 |
| $L_3(9)$ | 42456960 | 4 |
| $U_3(9)$ | 42573600 | 4 |
| $L_2(443)$ | 43468932 | 2 |
| $\operatorname{HS}$ | 44352000 | 2 |
| $L_2(449)$ | 45259200 | 2 |
| $L_2(457)$ | 47721768 | 2 |
| $L_2(461)$ | 48985860 | 2 |
| $L_2(463)$ | 49626192 | 2 |
| $J_3$ | 50232960 | 2 |
| $L_2(467)$ | 50923548 | 2 |
| $L_2(479)$ | 54950880 | 2 |
| $L_2(487)$ | 57750408 | 2 |
| $L_2(491)$ | 59185140 | 2 |
| $L_2(499)$ | 62125500 | 2 |
| $L_2(503)$ | 63631512 | 2 |
| $L_2(509)$ | 65935860 | 2 |

The enumeration gives 150 simple types, 286 two-factor socles,
54 three-factor socles and two four-factor socles. The latter
are $A_5^4$ and $A_5^3\times L_2(7)$, with respective outer orders
$2^4\cdot4!=384$ and $2^4\cdot3!=96$. Five factors have order at
least $60^5>2^{26}$. The computation retains separate socle types
when they have the same order.

## Refined orders

The generic comparison reaches the Higman lower bound at precisely
the following fourteen orders. Their refinements give these strict
upper bounds.

| Order | Count | Upper exponent |
| ---: | --- | ---: |
| 35389440 | Fixed radical-free quotient | 846 |
| 38535168 | Fixed radical-free quotient | 824 |
| 39321600 | Fixed radical-free quotient | 955 |
| 43253760 | Fixed radical-free quotient | 825 |
| 44040192 | Short presentation | 691 |
| 47185920 | Short presentation | 854 |
| 49545216 | Fixed radical-free quotient | 847 |
| 51118080 | Fixed radical-free quotient | 827 |
| 55050240 | Fixed radical-free quotient | 957 |
| 58982400 | Fixed radical-free quotient | 848 |
| 60555264 | Fixed radical-free quotient | 826 |
| 62914560 | Short presentation | 885 |
| 66060288 | Short presentation | 962 |
| 66846720 | Fixed radical-free quotient | 830 |

For each fixed-quotient order $n$, sum the
[fixed-quotient recurrence](fixed_radical_quotient.md) over every
radical-free quotient order dividing $n$, weighted by the
radical-free counts. The order 58982400 admits two-factor socles
of type $A_5^2$. The same recurrence includes all their overgroups.

For the four short-presentation orders the computation checks that no
product of two simple orders divides the group order. It then checks
that the list of possible almost-simple quotient orders agrees with
the lists at half each order. The quotient types, presentations and
possible coprime marks are exactly those used at half each order.
Apply the [preceding short-presentation bound](nonsolvable_33554432.md#refined-orders),
using the finite rank table through the pure radical order $2^{20}$.
[Order $2^{20}$ rank bounds](order_3145728.md)

The ordinary subtotal and all fourteen refined estimates are added
as integers. The computation checks the bound $2^{995}$ and the comparison
with the Higman lower bound using these exact integers.

~~~sh
python3 -B nonsolvable_67108864.py
~~~
