# The cumulative group-count comparison at exponents 33 through 48

For every $33\le m\le48$, the sum of the numbers of groups of
orders below $2^m$ is less than $g(2^m)$.

Write $H_m$ for the largest ordinary Higman lower bound and $L_m$
for the [disjoint Higman bound](cumulative_131072.md) at the same
rank. By [direct-factor cancellation](order_4096.md), the number
$D_m=g(2^m)-g(2^{m-1})$ of groups with no $C_2$ direct factor
satisfies $D_m\ge L_m$. The computation verifies $L_m>255H_m/256$
and $L_m>2^{J(m)}$, where $J(m)$ is the Higman polynomial.

## The smaller pure powers

For each $1\le a\le m-2$, each group $P$ of order $2^a$ gives
both $P\times C_3$ and a semidirect product $C_3\rtimes P$ in
which a nonzero character $P\to C_2$ acts by inversion. Their
Sylow 2-subgroups recover $P$. The direct product has a normal
Sylow 2-subgroup. The nontrivial action in the semidirect
product precludes both Sylow subgroups being normal, so its
Sylow 2-subgroup is nonnormal. Consequently
$$
2\sum_{a=1}^{m-2}g(2^a)\le \sum_{a=1}^{m-2} g(3\cdot2^a).
$$
The term for $a=0$ is already counted among the odd orders.
Thus the sum with the immediate prior power omitted is at
most the other nonpower contributions plus three halves of
the odd-part-three count.

## Odd part three at exponents 33 through 41

The [earlier cumulative comparison](cumulative_29_32.md) bounds
the odd-part-three count below $2^{32}$ by $H_{32}$. For each
$33\le k\le41$, the single order with odd part three in the
upper half is $3\cdot2^{k-2}$. The
[comparisons through 37](cofactor_three_m33_37.md) and
[through 41](cofactor_three_m38_41.md) bound its count by $H_k/32$.
The computation sums these rational bounds and checks that the
cumulative odd-part-three count is below $H_m/16$.

## Odd part three at exponents 42 through 48

Use the [finite rank and action bounds](cofactor_three_moving_frattini_42.md)
for the normal Sylow profiles with $d<40$ or $5w>3d$, and for
the neither-normal profiles with $d<12$ or $d<2w+5$. Here the
normal 2-kernel has order $2^n$, rank $d$ and width $w=n-d$.
The finite sum includes the fixed Frattini central-product
branch over all ranks. The computation checks that the whole
absolute sum is below $L_m/16$.

For the other profiles use the
[weighted central Frattini extension](frattini_extension_comparison.md)
of dimension $b+t=m-n$, where $b=2$ in the normal Sylow
cases and $b=3$ in the neither-normal case. To count only
targets included in $D_m$, discard planes that permit a
central involution outside the Frattini subgroup. Let $V$
be the source Frattini quotient and $S$ the image of the
inflation of $H^2(V,\mathbb F_2)$. For a nonzero $v\in V$
with a central involution above it, specifying the square at
$v$ and the polar evaluations against a complementary basis
of $V$ gives $d$ independent binary conditions. They descend
to $S$ because an inflated coboundary vanishes on the square
and commutators of that central involution in the split
pullback. If a central involution in a target maps to $v$,
every class in its plane meets all of these conditions, by
pushing out along each coordinate. The bad planes for $v$
are therefore contained in a codimension-$d$ subspace of $S$.
Their fraction is at most $2^{-(b+t)d}$ by the Gaussian
coefficient product formula. The union over $v$ leaves a
fraction greater than $1-2^{-(b+t-1)d}$ of the planes. The
marked-pair weights apply as before, and the retained
targets all contribute to $D_m$.

At $b=2$, the ratio of the normal action estimate to the
extension weight is at most $2^{-8}$ when $d\ge40$ and
$w\le3d/5$. This uses the normal
[action comparison](relative_normal_cofactor_three.md) and
[large-rank estimates](cofactor_three_cutoff_62.md), including
the cyclic and elementary abelian Frattini cases. At $b=3$
the [neither-normal comparison](s3_cofactor_three_weights.md#relative-comparison-at-high-rank)
gives ratio at most $2^{dw-d(d+1)/2+6w+9}\le2^{-6}$ when
$d\ge2w+5$.

In the Frattini extension weight write $A$ for the linear
automorphism image, $w_0$ for the second-layer rank and
$z$ for the central Frattini involution rank. Put
$Q=d(d+1)/2$. Its base logarithmic exponent is
$b(Q-w_0-z-b)$ after factoring out $|A|^{-1}$.
Changing $b$ to $b+t$ increases that exponent by
$t(Q-w_0-z-2b-t)\ge t(Q+d-m-w-b)$. Under the stated
rank restrictions and $m\le48$, the final parenthesis
is at least 17 for normal Sylow profiles and 20 for
neither-normal profiles. These bounds also ensure the
Gaussian coefficient comparison has the required dimension.
For fixed $t$, the source order is fixed and different
source ranks give different target ranks, so summing over
$t$ costs only a geometric factor. Allowing for discarded
planes, the relative contributions are bounded by
$$
\frac{2^{-8}}{(1-2^{-40})(1-2^{-17})}D_m<\frac{D_m}{255},
\qquad
\frac{2^{-6}}{(1-2^{-24})(1-2^{-20})}D_m<\frac{D_m}{63}.
$$
Their sum and the finite count give a total below $D_m/8$.

## The remaining orders and exact comparison

All other contributions have absolute bounds. The table
gives the fractions used with denominator $H_m$.

| Orders or groups | Fraction | Evidence |
| --- | ---: | --- |
| Odd parts 5, 7, 11 and 13 | $1/1024$ | [Early prime bound](prime_odd_four_absolute_33.md) and [later prime bound](prime_odd_four_bridge.md) |
| Solvable, odd parts 9 and 15 | $2^{-17}$ | [Coset count](cofactors_9_15_middle_coset.md), using its explicit disjoint Higman lower bound |
| Solvable, odd parts 17, 19, 21, 23, 29 and 31 | $1/1024$ | [Fixed odd parts](solvable_odd_parts_17_19_21_23_29_31.md) |
| Odd part 25 | $2^{-194}$ | [Prime square upper count](prime_square_twenty_five_bridge.md), compared directly with the exact $H_m$ in the midpoint computation |
| Odd part 27 | $2^{-90}$ | [Fixed-rank upper count](solvable_cofactor_27_uniform_lower.md) |
| Solvable mixed orders with odd part at least 33 | $7/16$ | [Fixed bands and shells](solvable_odd_parts_at_least_33.md), compared to $2^{J(m)}$ |
| Nonsolvable groups | $1/256$ | [Absolute nonsolvable upper count](nonsolvable_absolute_33.md) |
| All odd orders | $3/1024$ | [Odd-order polynomial](odd_order_comparison.md) and the [three cumulative exponents](cumulative_dyadic_49.md) |

The [exact computation](cumulative_33_48.py) uses the sharper integer
counts when available. It checks that three halves of the
odd-part-three fraction of $D_m$ plus the absolute allowance
divided by $L_m$ is smaller than one. In the earlier range it
uses the absolute odd-part-three count divided by $L_m$. In
the later range it uses $1/8$ directly. Adding back
$g(2^{m-1})$ proves the stated cumulative comparison.

```sh
python3 -B cumulative_33_48.py
```
