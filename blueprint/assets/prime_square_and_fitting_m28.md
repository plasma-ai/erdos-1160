# Four composite odd parts at exponent 28

The total number of solvable groups at orders $25\cdot2^{23}$,
$49\cdot2^{22}$, $75\cdot2^{21}$ and $2\cdot3^{17}$ is less than
$H/256$, where $H$ is the Higman lower bound at exponent 28 with
dimensions $(18,10)$. The [integer computation](prime_square_and_fitting_m28.py)
checks the four bounds and their sum.

For odd parts 25 and 49, keep the quotient types and character
actions in the [prime-square comparison](prime_square_odd_parts_m25.md).
Use Sylow exponents 23 and 22, respectively, and the applicable
[rank bounds](prime_odd_parts_m28.md).

For odd part 75, use the [fixed-Sylow count](solvable_odd_heavy_m26.md)
with the [rank bounds at exponent 21](order_6291456.md).

At order $2\cdot3^{17}$ the Sylow 3-subgroup is normal by Sylow's
theorem. The group is a semidirect product by $C_2$. At Frattini
rank $d$, conjugate the image of $C_2$ into a fixed Sylow 2-subgroup
of the automorphism group. The kernel of its action on the Frattini
quotient is a 3-group, so the number of choices is bounded by
$|\operatorname{GL}(d,3)|_2$. The
[prime-power rank bound](odd_order_comparison.md) gives at most
$3^{17d(17-d)/2}$ choices of the kernel. Sum the product over
$1\le d\le17$.
