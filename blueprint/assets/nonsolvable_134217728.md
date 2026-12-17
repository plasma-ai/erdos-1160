# Nonsolvable group counts between orders 67108864 and 134217728

Consider the nonsolvable groups with order $2^{26}<n<2^{27}$.
Their orders must be multiples of at least one nonabelian simple-group
order. The [exact computation](nonsolvable_134217728.py) streams the 1,504,201
possible orders by merging and deduplicating these progressions.
The total upper bound is below $2^{1110}$.
The Higman lower bound for $g(2^{27})$, with quotient dimension seventeen
and Frattini dimension ten, exceeds $2^{1144}$.

## Solvable radical and socle

Apply the [preceding recurrence](nonsolvable_67108864.md). A group with
nontrivial solvable radical has an elementary abelian minimal normal
subgroup contained in the radical. The quotient is nonsolvable of order
below $2^{26}$, so the preceding count applies. A group with trivial
solvable radical embeds in the automorphism group of its socle $S$.
The quotient by $S$ is a subgroup of $\operatorname{Out}(S)$.
The number of subgroups of order $i$ there is at most
$|\operatorname{Out}(S)|^{\Omega(i)}$, where $\Omega(i)$ counts prime
factors with multiplicity.

There are twenty-four additional simple types below $2^{27}$.
The computation checks the $L_2(q)$ rows using the order
$q(q^2-1)/\gcd(2,q-1)$ and the outer order $\gcd(2,q-1)f$ for
$q=p^f$. The classification yields the complete list by order.
[Breuer's simple groups by order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

| Simple group | Order | Outer order |
| --- | ---: | ---: |
| $L_2(521)$ | 70710120 | 2 |
| $U_3(11)$ | 70915680 | 6 |
| $L_2(523)$ | 71527572 | 2 |
| $L_2(529)$ | 74017680 | 4 |
| $L_2(541)$ | 79169940 | 2 |
| $L_2(547)$ | 81833388 | 2 |
| $L_2(557)$ | 86404068 | 2 |
| $L_2(563)$ | 89226492 | 2 |
| $L_2(569)$ | 92109720 | 2 |
| $L_2(571)$ | 93084420 | 2 |
| $L_2(577)$ | 96049728 | 2 |
| $L_2(587)$ | 101130708 | 2 |
| $L_2(593)$ | 104263632 | 2 |
| $L_2(599)$ | 107460600 | 2 |
| $L_2(601)$ | 108540600 | 2 |
| $L_2(607)$ | 111823968 | 2 |
| $L_2(613)$ | 115172892 | 2 |
| $L_2(617)$ | 117442248 | 2 |
| $L_2(619)$ | 118588020 | 2 |
| $L_2(625)$ | 122070000 | 8 |
| $L_2(631)$ | 125619480 | 2 |
| $L_2(641)$ | 131687040 | 2 |
| $L_2(643)$ | 132923532 | 2 |
| $L_2(512)$ | 134217216 | 9 |

There are 174 single-factor socles, 376 two-factor socles, 88
three-factor socles and five four-factor socles. The new four-factor
socles are $A_5^3\times A_6$, $A_5^2\times L_2(7)^2$, and
$A_5^3\times L_2(8)$, with outer orders 192, 64 and 144 respectively.
Five factors have order at least $60^5>2^{27}$. The computation retains
distinct socle types with the same order.

## Refinements

The generic bound applies the elementary abelian extension count to
every possible minimal normal subgroup order. For an order whose
generic bound reaches $2^{1115}$, use the smaller of that bound and
the refinement. The usual refinement is the
[fixed-quotient recurrence](fixed_radical_quotient.md), summed over
all radical-free quotient orders dividing the given order, with
the radical-free multiplicities. This also covers quotients whose
socles have several factors.

At orders 88080384, 94371840, and 132120576, use the short
presentations and markings from the [preceding comparison](nonsolvable_67108864.md).
The computation verifies that no product of two simple-group orders divides
any of these orders and that the almost-simple quotient orders are
exactly the inherited ones. The radical orders are doubled, using
the rank table through $2^{20}$ for pure radicals. For the mixed
radicals 393216, 786432, and 1572864, use the dedicated group counts.
[Order 393216](order_393216.md) · [Order 786432](order_786432.md) ·
[Order 1572864](order_1572864.md)

At order 125829120 the quotient by the solvable radical is $A_5$ or
$S_5$. The [odd-part-fifteen calculation](nonsolvable_cofactor_fifteen_m27.md)
gives a stronger bound using the involution lifts and the marked
order-five generator.

Exactly fifteen generic estimates meet or exceed the Higman lower
bound. These occur at the doubles of all fourteen preceding exceptions
and at 80216064. The two other orders selected for refinement,
82575360 and 121896960, already satisfy the pointwise comparison.
The computation verifies each of the following strict bounds.

| Order | Count used | Upper exponent |
| ---: | --- | ---: |
| 70778880 | Fixed radical-free quotient | 981 |
| 77070336 | Fixed radical-free quotient | 960 |
| 78643200 | Fixed radical-free quotient | 1107 |
| 80216064 | Fixed radical-free quotient | 943 |
| 82575360 | Fixed radical-free quotient | 850 |
| 86507520 | Fixed radical-free quotient | 961 |
| 88080384 | Short presentation | 791 |
| 94371840 | Short presentation | 956 |
| 99090432 | Fixed radical-free quotient | 983 |
| 102236160 | Fixed radical-free quotient | 963 |
| 110100480 | Fixed radical-free quotient | 1109 |
| 117964800 | Fixed radical-free quotient | 984 |
| 121110528 | Fixed radical-free quotient | 963 |
| 121896960 | Fixed radical-free quotient | 836 |
| 125829120 | Weighted involution lift | 925 |
| 132120576 | Short presentation | 1099 |
| 133693440 | Fixed radical-free quotient | 966 |

The computation adds the integers above over all candidate orders and
compares 32 times the sum directly with the Higman lower bound.

~~~sh
python3 -B nonsolvable_134217728.py
~~~
