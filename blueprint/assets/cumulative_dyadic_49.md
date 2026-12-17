# Smaller dyadic and odd-order counts from exponent 49

Let $g(k)$ count group isomorphism classes of order $k$.
For each $49\le m\le330$, the [exact computation](cumulative_dyadic_49.py)
checks
$$
\sum_{0\le a<m}g(2^a)<g(2^m)/64,\qquad
\sum_{\substack{1\le k<2^m\\k\ \mathrm{odd}}} g(k)
  <3\cdot2^{-10}g(2^m).
$$
The mixed-even bounds for [exponents 49 through 64](pointwise_middle_28_64.md),
[exponents 65 through 101](pointwise_middle_65.md) and
[exponents 102 through 330](pointwise_middle_102.md) give the cumulative
comparison for $49\le m\le330$. Their respective mixed-even
allowances are $5/8$, $87/128$, and $91/128$ of $g(2^m)$.
Each leaves room for both contributions above. The
[high-exponent cumulative proof](cumulative_331.md) gives it for all
remaining $m\ge331$.

## Finite ranks

For $47\le n\le67$, the [rank generator](adjacent_joint_metadata.cpp)
refines the [defined-bracket depth comparison](ordinary_depth_defined_rank_bounds.md).
It uses the same coarse interval pruning, power terms, breadth
ranges, elementary comparison and leading-map alternatives.
Here $d$ is the first-layer rank, $s$ is the Sims rank,
$u=\log_2|P'|$, $t=\log_2|\gamma_3(P)|$, $v=u-t$, $r$ is
the second-layer rank, and $\delta=n-d-u$.

For a higher layer, choose its defining commutator generators
in a fixed order on the available brackets. The relative-order
array of that layer is then recorded in this order. For the
transition to a layer of logarithmic order $y$, if $N$ bracket
positions are available, there are at most $\binom{N}{y}$
choices when the higher layers are elementary, and at most
$\max_{k\le y}\binom Nk$ in general. The candidate list is the
selected weight-two brackets at the first transition and at
most $sx$ positions at a source layer of logarithmic order $x$
thereafter. These are the defining-pair counts of the
[low-rank depth proof](low_rank_strict_deep_both.md)
and the generating lists of the Sims construction.
[Li and Qiao, Section 2.1](https://arxiv.org/html/2610.14509v3#S2.SS1)

Add the ceiling of the binary logarithm of this binomial
to each transition and remove the separate allowance
$t\lceil\log_2(s\max(t,r_{\max}))\rceil$. When $\delta\le1$,
the higher layers are elementary by the defined-bracket
argument. Their shapes are determined by their sizes. Sum
over the actual size and breadth choices at each transition
and remove their separate allowance $3t-2$ for $t>0$.
The logarithmic sum rounds each term up on a fixed binary
grid, then takes the ceiling of its logarithm. At fixed
$n,d$, enumerate the feasible coordinates $u,t,s,r$.
The two multiplicity dimensions have at most
$(\min(\delta,d-s)+1)(d-s+1)$ possible pairs at this
profile. The ceiling of the logarithm of the resulting
weighted profile count replaces the coarse allowance.
This uses the dimensions in the
[joint array count](low_rank_saturated.md#fixed-data-estimates).

## Selected leading brackets

Suppose the leading bracket $L_1\times C_{\mathrm{core}}\to L_2$
is fixed. The leading values in $L_3$ of the selected
$L_2\times C_{\mathrm{core}}$ brackets determine the whole
core bracket of this weight. Indeed, process the core
columns in order. An omitted value in column $k$ has
a second-layer generator of the form $[g_{1,a},g_{1,\ell}]$
with $a<\ell<k$. Homogeneous Jacobi expresses its
bracket with $g_{1,k}$ in terms of the already fixed
leading brackets into $L_2$ and the earlier columns.
[Li and Qiao, Section 2.3](https://arxiv.org/html/2610.14509v3#S2.SS3)

The first-transition leading cost can therefore use the
number of selected entries less the entries fixed by
defining commutators. If the target size is $y$ and
$e_0$ entries are defining, this gives the cap
$(N-e_0)y$ on the leading coefficient exponent. The
breadth cap remains available.

For the original map bound, choose the first-layer
core-involving brackets, then the selected higher
brackets. Once these are fixed the full higher core
brackets are fixed. The outside-to-outside first-layer
brackets still get the saving of Proposition 4.3.
For the smaller full leading-map envelope, fix that
whole map first and then apply the selected count.
These two orders of counting justify minimizing both
the leading cap and the map envelope for each breadth.
[Li and Qiao, Propositions 4.2 and 4.3](https://arxiv.org/html/2610.14509v3#S4)

For $\delta=0$, set $h=s-1$. The
[common-factor theorem](strict_nonsaturation_star.md)
gives an adapted $h$-space in the dual leading map when
$2h-r\ge10$. The [elementary layer refinements](elementary_layer_refinements.md)
give the same conclusion at threshold eight for $d=s$ and
nine for $d=s+1$ or $s+2$. Use the adapted core basis
$a,x_1,\ldots,x_h$ and extend it by vectors killed by the
adapted covectors. Each mandatory defining bracket $[a,x_i]$
has a new nonzero coordinate in the adapted quotient at its
flag step. Choose the remaining $r-h$ pairs from the $\binom{s}{2}-h$
other pairs, then list them in flag order. Once specified,
the dual map determines the leading values in the defining
basis. Its exponent is $(r-h)(\binom d2-r)+2$ if $r>h$
and zero if $r=h$. Use this in the map alternative without
separate multiplicity saving.

In the same alternative with $\delta=0$, count the elementary
graded brackets first. The [square identities and joint bracket count](elementary_layer_refinements.md)
show that the graded bracket and the first-layer square values
in $L_2$ determine every higher square into its adjacent layer.
Remove those prescribed power coordinates. The kernel of a
surjection from the chosen bracket positions determines both
the greedy defining basis and the leading coefficients, giving
the additional Gaussian cap on their joint count. In the adapted
case $d=s=r+1$, the same note gives a further restriction on the
first-layer squares. These two square savings concern different
coordinates.

Take the maximum conditional exponent after the profile
allowances. Choosing the smaller bound can partition the count
among the coarse, depth, prescribed-square and adapted estimates.
Three bits suffice to add these counts and the abelian count.
The elementary rank bound remains available for their sum.

## Aggregate arithmetic

For $68\le n\le91$ use the defining-commutator rank generator. For later $n\le329$ use the smaller of the ordinary and map-depth kernel exponents where both are available. Sum the rank bounds with upward rounding to sixteenth-bits. By direct-factor cancellation, the sum is bounded by the upper bound at exponent $m-1$ plus $m-1$ times the one at exponent $m-2$. Compare with the exact Higman construction for the first few exponents and the rational Higman exponent for the rest.

For odd orders, use the three separate exponents from the [odd-order proof](odd_order_comparison.md). They bound the mixed odd orders, composite prime powers, and primes together with the trivial group, respectively. The computation evaluates the odd-order cubic at $M/m$ in its decreasing region and uses the Bernstein cap outside that region. Each family is more than ten bits below the Higman lower exponent in this range. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

The computation uses GCC or Clang in C++17 mode for the adjacent rank generator, which uses 128-bit integers and `__builtin_clzll`.

~~~sh
python3 -B cumulative_dyadic_49.py | diff -u cumulative_dyadic_49.log -
~~~
