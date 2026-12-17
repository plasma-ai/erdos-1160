# Nonsolvable group counts through order 1048575

The [integer computation](nonsolvable_1048576.py) bounds the sum of the
nonsolvable group counts over $524289\le n<1048576$ by $2^{414}$.
This also bounds the count at each order. The Higman construction
with quotient dimension thirteen and central Frattini dimension
seven gives more than $2^{422}$ groups at order 1048576.

Use the [normal-kernel recurrence](nonsolvable_524288.md) with the
same elementary abelian extension factors. A nonsolvable order
must be divisible by the order of at least one nonabelian simple
group. The computation uses this condition to omit orders with
nonsolvable count zero.

The nine additional simple orders beyond 524288 are 546312,
604800, 612468, 647460, 721392, 885720, 976500, 979200, and
1024128. The outer automorphism group orders in the same order
are 2, 2, 2, 2, 2, 4, 6, 4, and 2. There are 57 simple types
through order 1048575. The products of two simple factors are
counted as before. There are two possible products of three
simple factors, $A_5^3$ of order 216000 and
$A_5^2\times L_2(7)$ of order 604800. The first has outer order
$2^3\cdot 3!=48$, and the second has outer order
$2^3\cdot 2!=16$. Four factors would have order at least
$60^4>1048575$.
[Breuer's simple groups by order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

At the five orders below use the cited short-presentation bounds
directly on the quotient by the solvable radical. The computation
checks that no product of two simple orders divides any listed
order. It checks the possible quotient orders by testing all
simple orders and candidate outer indices. The quotient
isomorphism types follow from the same outer groups as at half
these orders.

| Order | Quotients by the solvable radical |
| ---: | --- |
| 688128 | $L_2(7)$ and $\operatorname{PGL}_2(7)$ |
| 737280 | $A_5$, $S_5$, and the five groups over $A_6$ |
| 860160 | $A_5$, $S_5$, $L_2(7)$, and $\operatorname{PGL}_2(7)$ |
| 983040 | $A_5$ and $S_5$ |
| 1032192 | $L_2(7)$, $\operatorname{PGL}_2(7)$, and $L_2(8)$ |

The short presentations and marked generator arguments at each
order are the ones in the [previous nonsolvable proof](nonsolvable_524288.md).
For the $A_5$ quotient of order 737280, replace the generic radical
count by the [order 12288 bound](order_12288.md). With a marked
order-five generator and the other generator unrestricted, the
extension factor is
$$
|\operatorname{GL}(12,2)|_5\cdot 12288^{15}.
$$
Here the exponent 15 is the generator-rank bound 13 on the radical
plus two unrestricted relators. The 5-part of the automorphism
group of the radical is bounded by the 5-part of
$\operatorname{GL}(12,2)$ as in the earlier mixed-radical case.
All factors in the computation are integers.
