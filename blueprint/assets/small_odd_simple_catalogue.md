# Simple groups with odd order part at most 1023

The [simple-order balance inequality](simple_order_balance.md)
gives $|T| \le |T|_{2'}^{11/5}/2$ for every nonabelian simple group $T$.
If $|T|_{2'}\le1023$, then $|T|<2^{21}$. Filter the complete
67-type catalogue through that order, retaining both types at order
20160. This gives the following 22 types. Exactly eight have odd
part at most 255 and exactly seventeen have odd part at most 511.
[Breuer's catalogue with group and outer automorphism orders](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

| Group | Odd part | Order | Outer order |
| --- | ---: | ---: | ---: |
| $A_5$ | 15 | 60 | 2 |
| $\operatorname{PSL}_2(7)$ | 21 | 168 | 2 |
| $A_6$ | 45 | 360 | 4 |
| $\operatorname{PSL}_2(8)$ | 63 | 504 | 3 |
| $\operatorname{PSL}_2(17)$ | 153 | 2448 | 2 |
| $\operatorname{PSL}_2(11)$ | 165 | 660 | 2 |
| $\operatorname{PSU}_3(3)$ | 189 | 6048 | 2 |
| $\operatorname{PSL}_2(16)$ | 255 | 4080 | 4 |
| $\operatorname{PSL}_2(13)$ | 273 | 1092 | 2 |
| $A_7$ | 315 | 2520 | 2 |
| $A_8$ | 315 | 20160 | 2 |
| $\operatorname{PSL}_3(4)$ | 315 | 20160 | 12 |
| $\operatorname{PSL}_3(3)$ | 351 | 5616 | 2 |
| $\operatorname{PSp}_4(3)$ | 405 | 25920 | 2 |
| $\operatorname{Sz}(8)$ | 455 | 29120 | 3 |
| $\operatorname{PSL}_2(31)$ | 465 | 14880 | 2 |
| $M_{11}$ | 495 | 7920 | 1 |
| $\operatorname{PSL}_2(23)$ | 759 | 6072 | 2 |
| $\operatorname{PSL}_2(19)$ | 855 | 3420 | 2 |
| $\operatorname{PSL}_2(25)$ | 975 | 7800 | 4 |
| $\operatorname{PSU}_3(4)$ | 975 | 62400 | 4 |
| $\operatorname{PSL}_2(32)$ | 1023 | 32736 | 5 |

## Direct check against the classification

The odd parts of the alternating orders are nondecreasing in the
degree, with $|A_9|_{2'}=2835$. The relevant degrees are 5 through 8.
Only $M_{11}$ has odd part at most 1023 among the sporadic groups.
[Alternating and sporadic orders](simple_order_balance_sporadic.md)

For odd defining characteristic, a simple group with unipotent
power $q^N$ has odd part at least $q^N$. For $N\ge7$ this
exceeds 1023. When $N=6$, only $q=3$ remains, and the odd parts
of $\operatorname{PSL}_4(3)$, $\operatorname{PSU}_4(3)$
and $G_2(3)$ are $47385,25515,66339$, respectively.
For $N=4$, test $q=3,5$ in the symplectic order formula.
Only $\operatorname{PSp}_4(3)$ qualifies. For $N=3$, test
$q=3,5,7,9$ in the linear and unitary order formulas.
Only $\operatorname{PSL}_3(3)$ and $\operatorname{PSU}_3(3)$
qualify. The small Ree family starts at $q=27$ and has
$N=3$. Its unipotent order factor already exceeds 1023.

For $\operatorname{PSL}_2(q)$ with odd $q$, exactly one of
$q-1,q+1$ has valuation one at two. Thus the odd part of the
order is at least $q(q-1)/2$, so $q\le45$. The qualifying odd
prime powers are $5,7,9,11,13,17,19,23,25,31$. For even $q$
the odd part is $q^2-1$, giving $q=4,8,16,32$.

For linear groups in characteristic two with $n\ge3$, bounding
the central divisor by $q-1$ shows that the odd part is at least
$(q+1)\prod_{i=3}^n(q^i-1)$. This exceeds 1023 for $n\ge5$,
for $n=4$ and $q\ge4$, and for $n=3$ and $q\ge8$.
The survivors are $\operatorname{PSL}_3(2)$, $\operatorname{PSL}_3(4)$
and $\operatorname{PSL}_4(2)$. For the unitary groups, the same
argument using $q+1$ gives the lower bound
$(q-1)\prod_{i=3}^n(q^i-(-1)^i)$. Only
$\operatorname{PSU}_3(4)$ and $\operatorname{PSU}_4(2)$ qualify
after excluding the nonsimple $\operatorname{PSU}_3(2)$.

For even $q$, the rank-three symplectic odd part is at least
$3\cdot15\cdot63=2835$. The rank-two case with $q\ge4$ has
odd part at least $15\cdot255=3825$. The odd-dimensional
orthogonal groups coincide with the symplectic groups in this
characteristic. The even-dimensional orthogonal families start with
rank four and have the product of the first three symplectic factors
as a divisor of the odd part. The exceptional order formulas give
the following checks in characteristic two.

| Family | Lower bound on odd part or qualifying parameter |
| --- | --- |
| $G_2(q)$ | At $q\ge4$, $(4^6-1)(4^2-1)>1023$. |
| Triality | At $q\ge2$, $273\cdot63\cdot3>1023$. |
| Suzuki | The parameter $q=8$ qualifies. At $q\ge32$, $(32^2+1)(32-1)>1023$. |
| Large Ree and Tits | At $q\ge2$, the odd part is at least $65\cdot15\cdot9=8775$. |
| $F_4(q),E_7(q)$ | The order factors of degrees 2, 6, and 8 give at least $3\cdot63\cdot255$. |
| $E_6(q)$ and its twist | The order factors of degrees 2, 5, and 6 give at least $3\cdot31\cdot63/3$. |
| $E_8(q)$ | The order factors of degrees 2, 8, and 12 give at least $3\cdot255\cdot4095$. |

[Byott, Tables 1 to 4](https://nyjm.albany.edu/j/2015/21-40p.pdf)

Identify $\operatorname{PSL}_2(4)\cong A_5$,
$\operatorname{PSL}_2(9)\cong A_6$,
$\operatorname{PSL}_3(2)\cong\operatorname{PSL}_2(7)$,
$\operatorname{PSL}_4(2)\cong A_8$,
and $\operatorname{PSU}_4(2)\cong\operatorname{PSp}_4(3)$.
The exceptional small derived groups $\operatorname{Sp}_4(2)'$,
$G_2(2)'$ and $\vphantom{G}^2G_2(3)'$ have already occurred as
$A_6$, $\operatorname{PSU}_3(3)$ and $\operatorname{PSL}_2(8)$.
The resulting list agrees with the finite catalogue filter.

## Products of simple factors

Every factor has odd part at least 15, so a product with odd
part at most 1023 has at most two factors. The possible two-factor
socles are listed below. Multiply the outer orders of the factors
and include a factor two when the types coincide.

| Socle | Odd part | Order | Outer order |
| --- | ---: | ---: | ---: |
| $A_5^2$ | 225 | 3600 | 8 |
| $A_5\times\operatorname{PSL}_2(7)$ | 315 | 10080 | 4 |
| $\operatorname{PSL}_2(7)^2$ | 441 | 28224 | 8 |
| $A_5\times A_6$ | 675 | 21600 | 8 |
| $A_5\times\operatorname{PSL}_2(8)$ | 945 | 30240 | 6 |
| $\operatorname{PSL}_2(7)\times A_6$ | 945 | 60480 | 8 |
