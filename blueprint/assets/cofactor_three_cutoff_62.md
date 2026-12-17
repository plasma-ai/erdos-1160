# All groups of odd part three from comparison exponent 62

For every integer $m\ge62$, fewer than $g(2^m)/8$ groups of order
below $2^m$ have odd part three. The kernel is the Sylow 2-subgroup
if either Sylow subgroup is normal. Otherwise it is the kernel of
the action on the three Sylow 2-subgroups. Use $n$ for its order
exponent, $d$ for its Frattini rank, and $w=n-d$.

## Kernel exponents at least 57

In the finite range $57\le n\le94$, use the two low-rank
comparisons for [strictly nonsaturated](low_rank_strict_deep_both.md)
and [saturated or binary-endpoint](cofactor_three_low_saturated_depth.md)
kernels. The [strict high-rank comparison](strict_high_smaller.md)
handles all strictly nonsaturated kernels with $d\ge5n/8$.
The [remaining saturated or binary-endpoint comparison](cofactor_three_middle_saturated_depth.md)
covers $5n/8\le d<2w+5$. All of these comparisons give a deficit
of at least $n$ from $J(n+2)$ for the normal Sylow cases and from
$J(n+3)$ for the neither-normal case, where
$$J(k)=2k^3/27-4k^2/9+2k/9-2.$$
The two fixed-kernel abelian bounds follow by the partition count
$2^n$ and the action weights $2^{n+1}$ and $2^{n^2/2+13}$.

For $n\ge95$, the finite and uniform parts of the
[kernel comparison](cofactor_three_cutoff_98.md)
give the same geometric bounds for the rank ranges to which they
apply. At $n=95$ its two high-rank strict bounds cost $2^{-50}$.
The total geometric contribution over $n\ge57$ is thus at most
$10\cdot2^{1-57}+2\cdot2^{-50}$ times $g(2^m)$, since each
target dyadic order is at most $2^m$ when the corresponding mixed
order occurs.

The [relative neither-normal comparison](s3_cofactor_three_weights.md#relative-comparison-at-high-rank)
counts all remaining ranks with $d\ge2w+5$ for a fraction at most
$4/63$. In the remaining normal Sylow families we have $w\le3d/5$
and $d\ge40$. For $57\le n\le94$, the latter follows from
$d\ge2w+5$. At larger $n$ it also holds in the high-rank normal
range $d>5n/8$.

Apply the extension weights in the
[normal rank comparison](relative_normal_cofactor_three.md).
For fixed $w$ start at $d_0=\max(40,\lceil5w/3\rceil)$.
Each non-elementary type outside the cyclic Frattini case has
extension weight at least $2^{\min(4d-4w-15,3d-2w-15)}$.
Use the [order-three action bound](order_three_sylow_action.md)
$2^{d+1}$. The minimum extension exponent is at least
$8d_0/5-15$ initially and increases by at least three at each
rank. Thus the ratio summed over all ranks at fixed $w$ is
at most $(4/3)2^{16-3d_0/5}\le1/192$. The cyclic Frattini
weight is at least $2^{2d-11}$, giving ratio summed over ranks
at most $2^{13-d_0}$. The elementary abelian sum costs at most
$41\cdot2^{7-40}$. These three fractions together are less
than $1/32$. Distinct $w$ give disjoint target ranks after
multiplication by an elementary abelian direct factor.

## Smaller kernels

Use the [finite kernel table](unweighted_finite_kernels.tsv)
for $19\le n\le56$ and the rank upper bound $(n+1)2^{n^3/8}$
for all $n$. Add $n^2/2+13$ to cover either action weight.
Rounding up the maximum over $0\le n\le56$ gives at most 15499
bits. There are fewer than $2^7$ terms including both Sylow
cases. The entire family therefore has logarithmic count below
15506. The gap at $J(62)$ is $12184/27>6$, so the family costs
less than $g(2^m)/64$ at every $m\ge62$.

Adding the relative, geometric and smaller-kernel fractions gives
less than $1/8$. The [exact computation](cofactor_three_cutoff_62.py)
checks the new finite kernel profiles and the comparison constants.
