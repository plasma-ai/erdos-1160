# Nonsolvable group bounds through order 524287

The [integer computation](nonsolvable_524288.py) gives a nonsolvable upper bound below $2^{335}$ at each new order $262145\le n<524288$. The largest upper bound is at 491520. The sum of the new nonsolvable upper bounds is below $2^{353}$. The Higman construction with quotient dimension twelve and Frattini dimension seven gives more than $2^{356}$ groups at order 524288.

The induction is the same as in the [order-262144 proof](nonsolvable_262144.md), using a minimal elementary abelian normal subgroup in the solvable radical when the radical is nontrivial. For a radical-free group the seven additional simple orders are 265680, 285852, 352440, 372000, 443520, 456288 and 515100. The first has outer automorphism order eight, and the other six have outer automorphism order two. This gives 48 simple types in the enlarged interval. The only three-factor socle is $A_5^3$, since $60^2\cdot168>524287$. Its outer automorphism group has order $2^3\cdot3!=48$. Thus it contributes one possibility at 216000 and at most 48 at 432000, the only possible indices being one and two. Four simple factors cannot fit. [Breuer's simple and outer automorphism group orders](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

Five orders require the short presentations already used at half those orders. Their odd parts are unchanged, and a fresh divisibility check gives the same quotient lists. The computation also excludes products of two simple factors at every exceptional order.

| Order | Possible quotients by the solvable radical |
| ---: | --- |
| 344064 | $L_2(7)$ and $\operatorname{PGL}_2(7)$ |
| 368640 | $A_5$, $S_5$, and the five groups over $A_6$ |
| 430080 | $A_5$, $S_5$, $L_2(7)$ and $\operatorname{PGL}_2(7)$ |
| 491520 | $A_5$ and $S_5$ |
| 516096 | $L_2(7)$, $\operatorname{PGL}_2(7)$ and $L_2(8)$ |

At 344064 and 491520 the radicals are 2-groups, and the [rank-sensitive estimates](nonsolvable_262144.md) apply directly. At 368640 and 430080, use the [mixed-radical presentation estimates](nonsolvable_131072.md). At 516096 use the same estimates for $\operatorname{PGL}_2(7)$ and $L_2(8)$. For $L_2(7)$, write the standard presentation with $z=ab$ as one generator, so that $z$ has order seven and $z^7=1$ is a relator. The radical has order $3072=2^{10}\cdot3$. Schur–Zassenhaus gives an order-seven lift. A Sylow 7-subgroup of the radical automorphism group preserves a Sylow 2-subgroup and a Sylow 3-subgroup by orbit counting. It centralizes the latter and acts faithfully on the former, which bounds its order by the 7-part of $|\operatorname{GL}(10,2)|$. The order-seven lift thus saves one relation value and one unrestricted generator conjugation. [ATLAS presentations](https://brauer.maths.qmul.ac.uk/Atlas/lin/L27/L27.html)
