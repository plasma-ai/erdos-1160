# Nonsolvable group bounds through order 262143

The [integer computation](nonsolvable_262144.py) bounds the nonsolvable count by $2^{283}$ at every new order $131073\le n<262144$. The largest bound occurs at 258048. The induction uses the [order-131072 calculation](nonsolvable_131072.md) whenever $n<131072$. At larger orders, a nontrivial solvable radical supplies an elementary abelian normal subgroup and the same extension count as in the earlier calculation.

If the group is radical-free, its structure is determined by a subgroup of the outer automorphism group of its socle as before. The additional simple orders are 150348, 175560, 178920, 181440, 194472, 246480 and 262080. The corresponding outer orders are 2, 1, 2, 2, 2, 2 and 6. The resulting table has 41 types, counting both types of order 20160. For socles of length at most two, the computation uses the same generation bound for the subgroups of the outer groups. A socle of length three must be $A_5^3$, because $60^2\cdot168>262143$. It has order 216000, and its index in the group must be one since $2\cdot216000>262143$. A socle of length four is impossible. [Breuer's simple types and outer automorphism groups](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

## Five short-presentation bounds

For the five orders in the table, checking divisibility by the simple group orders shows that there is exactly one nonabelian composition factor in any nonsolvable group of that order. The five possible groups over $A_6$ are $A_6$, its three distinct index-two overgroups in $\operatorname{Aut}(A_6)$, and $\operatorname{Aut}(A_6)$.

| Order | Possible quotients by the solvable radical |
| ---: | --- |
| 172032 | $L_2(7)$ and $\operatorname{PGL}_2(7)$ |
| 184320 | $A_5$, $S_5$, and the five groups over $A_6$ |
| 215040 | $A_5$, $S_5$, $L_2(7)$ and $\operatorname{PGL}_2(7)$ |
| 245760 | $A_5$ and $S_5$ |
| 258048 | $L_2(7)$, $\operatorname{PGL}_2(7)$ and $L_2(8)$ |

For the mixed-radical cases, use the [previous presentation estimates](nonsolvable_131072.md). The direct estimates for $L_2(7)$, $\operatorname{PGL}_2(7)$ and $L_2(8)$ use two generators and four relators, and the five groups over $A_6$ have two generators and at most five relators. The $A_5$ and $S_5$ quotients at orders 184320 and 215040 have radicals of order $2^c q$ with $q=3$ or $q=7$. The order-five generator lifts by Schur–Zassenhaus and its action is counted in a fixed Sylow 5-subgroup of the radical automorphism group, of order at most the 5-part of $|\operatorname{GL}(c,2)|$ by the earlier argument. [ATLAS presentations for $L_2(7)$ and $\operatorname{PGL}_2(7)$](https://brauer.maths.qmul.ac.uk/Atlas/lin/L27/L27.html) · [ATLAS presentation for $L_2(8)$](https://brauer.maths.qmul.ac.uk/Atlas/lin/L28/) · [ATLAS presentations over $A_6$](https://brauer.maths.qmul.ac.uk/Atlas/alt/A6/A6.html#pres)

At order 245760 the radical is a 2-group and the same rank-sensitive count as at order 122880 applies. At order 172032 it is also a 2-group. For $L_2(7)$ use the two-generator, four-relator presentation with $z=ab$ as the order-seven generator in place of $b$, using its relator $z^7=1$. For $\operatorname{PGL}_2(7)$ use its two-generator, four-relator presentation with the order-three generator. In both cases the marked generator can lift with the same odd order by Schur–Zassenhaus. Thus there are at most $|\operatorname{GL}(d,2)|_p$ choices for its action at rank $d$, at most $|R|^d$ choices for the other generator's action, and at most $|R|^3$ choices for the remaining relation values. [Rank-sensitive extension count](mixed_16384.md)
