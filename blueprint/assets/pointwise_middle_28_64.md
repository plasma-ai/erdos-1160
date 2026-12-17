# The pointwise group-count comparison at exponents 28 through 64

For every integer $28\le m\le64$ and every positive integer $n<2^m$,
the number $g(n)$ of group isomorphism classes is less than $g(2^m)$.
The [earlier finite comparisons](../proof.md#finite-orders-through-exponent-32) cover $m\le27$.
The [middle range](pointwise_middle_65.md),
[larger finite range](pointwise_middle_102.md), and
[uniform tail](pointwise_cutoff_331.md) cover $m\ge65$. Together
these prove the pointwise comparison at every exponent in
[Erdős Problem 1160](https://www.erdosproblems.com/1160).

The [exponent-28 comparison](order_268435456.md) and the
[comparisons at exponents 29 through 32](cumulative_29_32.md)
bound the entire sum over orders below $2^m$ by $g(2^m)$,
which gives the strict pointwise comparison in those cases.

## The mixed even orders from exponent 33

Write a mixed even order as $2^a h$ with $a\ge1$ and odd $h>1$.
Let $H_m$ be the largest class-two Higman lower bound for $g(2^m)$
and write $G_m=g(2^m)$. Each entry bounds the total number of
isomorphism classes in its family below $2^m$.

| Groups | $33\le m\le41$ | $m=42$ | $43\le m\le64$ |
| --- | ---: | ---: | ---: |
| Odd part three | $H_m/16$ | $G_m/8$ | $G_m/8$ |
| Odd parts five and seven | $H_m/512$ | $H_m/512$ | $H_m/512$ |
| Odd parts eleven and thirteen | $H_m/2^{23}$ | $H_m/2^{23}$ | $H_m/2^{23}$ |
| Solvable, odd parts nine and fifteen | $H_m/2^{17}$ | $H_m/2^{17}$ | $H_m/2^{17}$ |
| Solvable, odd parts $17,19,21,23,29,31$ | $H_m/1024$ | $H_m/1024$ | $H_m/1024$ |
| Odd part 25 | $H_m/2^{189}$ | $H_m/2^{189}$ | $H_m/2^{189}$ |
| Odd part 27 | $H_m/2^{21}$ | $H_m/2^{21}$ | $H_m/2^{21}$ |
| Solvable, odd parts at least 33 | $H_m/4096$ | $H_m/4096$ | $7G_m/16$ |
| All nonsolvable groups | $H_m/256$ | $H_m/256$ | $25G_m/1024$ |

For odd part three, the
[finite cumulative check](cofactor_three_cumulative_33_41.md)
uses the upper-half comparisons and the earlier cumulative bounds.
The [Frattini action and rank comparison](cofactor_three_moving_frattini_42.md)
gives the bound from exponent 42. The
[small-prime bounds](prime_five_seven_middle.md) and
[eleven and thirteen comparison](cofactors_11_13_middle.md)
give their indicated absolute fractions. The [coset comparison](cofactors_9_15_middle_coset.md)
for solvable odd parts nine and fifteen uses the disjoint Higman
construction at the rank maximizing $H_m$. The disjoint lower bound
at this rank is at most $H_m$, so the same absolute fraction applies.

The remaining small solvable cohorts follow from the
[fixed odd-part comparison](solvable_odd_parts_17_19_21_23_29_31.md),
[odd part 25](prime_square_twenty_five_bridge.md), and
[odd part 27](cofactor_27_middle.md). In the fixed odd-part
comparison, the pointwise lower comparator is the maximum of the
Higman polynomial lower exponent and numeric Higman lower exponents.
Each is below $\log_2 H_m$.

For [solvable odd parts at least 33](solvable_odd_parts_at_least_33.md),
the exact finite sum of the fixed odd-part and large-shell upper
bounds has gap at least $601/48$ bits from the polynomial Higman
exponent for $33\le m\le42$. The general grouped comparison gives
the stated fraction for larger exponents. The nonsolvable count uses
the [absolute comparison through exponent 42](nonsolvable_absolute_33.md)
and the [remaining finite shell comparisons](nonsolvable_mixed_43.md).
Burnside's theorem ensures that all groups in the small prime and
prime-power odd-part cohorts are solvable.

Adding the rows and using $H_m\le G_m$ bounds the mixed even count
by $G_m/4$ up to exponent 42 and by $5G_m/8$ afterwards. Thus each
mixed even order satisfies the required strict comparison.

## Odd orders and powers of two

The [odd-order theorem](odd_order_comparison.md) gives the
strict comparison for odd $n$. For $n=2^a<2^m$, cancellation
makes the map $P\mapsto P\times C_2^{m-a}$ injective on
isomorphism classes. The cyclic group of order $2^m$ is outside
its image. At $n=2^m$ the statement is equality.

The [exact computation](pointwise_middle_28_64.py) runs the constituent
finite checks with assertions enabled and verifies the budget sums.
