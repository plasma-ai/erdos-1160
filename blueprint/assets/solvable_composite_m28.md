# The solvable composite orders at exponent 28

Let $H$ be the Higman lower bound on $g(2^{28})$ with quotient
dimension 18 and Frattini dimension 10. Apply the
[exponent-type screen](composite_type_screen.md) to even orders
$2^a h$ in $(2^{27},2^{28})$ with composite odd part $h$.

Extend the list of prime weights through 29. The sum of the nine
lower weights exceeds 28, so the list contains every possible
support. The [explicit computation](solvable_composite_m28.py) checks each
vertex of the weight simplex against $H/2^{33}$. The 280 failing
types produce 725 distinct orders. The remaining types contribute
less than $H/128$ because there are fewer than $2^{26}$ even orders
in the interval.

For the explicit orders use the Fitting subgroup estimates from
the [previous composite count](order_134217728.md). The bound on the
2-kernel uses the new rank estimates through exponent 25 from the
[prime odd-part comparison](prime_odd_parts_m28.md). For a mixed
quotient of order at least $2^{26}$ and below $2^{27}$, use the
dedicated or generic solvable bound and the nonsolvable bound from
the exponent-27 computation. Lower quotient orders use the same bounds
as in the previous comparison.

The [combined computation](order_comparison_268435456.py) checks that the sum of the
generic bounds for all but eighteen of the explicit orders is less
than $H/32$. It substitutes these estimates for the remaining orders
and checks that their sum is also less than $H/32$.

| Orders $2^a h$, listed as $(a,h)$ | Proof |
| --- | --- |
| $(23,21)$ | [Odd part 21](cofactor21_m28.md) |
| $(23,27)$ | [Odd part 27](cofactor_27_m28.md) |
| $(21,81)$ | [Odd part 81](cofactor_eighty_one_m28.md) |
| $(24,9),(24,15)$ | [Odd parts 9 and 15](cofactors_9_15_m28.md) |
| $(22,45),(22,51)$ | [Odd parts 45 and 51](cofactors_45_51_m28.md) |
| $(22,63),(21,117)$ | [Odd parts 63 and 117](cofactors_63_117_m28.md) |
| $(23,25),(22,49),(21,75),(1,3^{17})$ | [Prime squares and odd Fitting subgroups](prime_square_and_fitting_m28.md) |
| $(19,405),(20,135),(20,189),(20,225),(20,243)$ | [Five large composite odd parts](solvable_high_odd_m28.md) |
