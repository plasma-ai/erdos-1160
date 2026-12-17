# Cumulative group counts at exponents 29 through 32

Let $g(n)$ count the isomorphism classes of groups of order $n$.
For $29\le m\le32$,
$$\sum_{1\le n<2^m}g(n)<g(2^m).$$
In particular this gives the pointwise comparison at each of these
exponents in [Erdős Problem 1160](https://www.erdosproblems.com/1160).

Write $H_m$ for the largest Higman lower bound at exponent $m$.
Use the same Higman parameters and restrict to groups with no
direct factor $C_2$ to obtain the lower bound $D_m$. Direct factor
cancellation makes the product map $P\mapsto P\times C_2$ from
order $2^{m-1}$ injective, with image disjoint from the groups counted
by $D_m$. Consequently $g(2^m)\ge g(2^{m-1})+D_m$.
[Disjoint Higman construction](cumulative_131072.md)

## Groups in the new interval

In $2^{m-1}<n<2^m$ the single order with odd part three is
$3\cdot2^{m-2}$. Let $B_m$ be its upper bound from the exact
normal and neither-normal Sylow estimates. The computation uses
the integer counts from the two odd-part-three comparisons.
[Exponent 29](cofactor_three_m29.md) · [Exponents 30 through 32](cofactor_three_m30.md)

For all other solvable mixed even groups, the following budgets
bound the entire sum over orders less than $2^m$. Each is stated
as a fraction of $H_m$. The comparisons that use the disjoint
Higman lower bound remain valid with the larger denominator $H_m$.

| Odd part | Budget | Source |
| --- | ---: | --- |
| $5,7,11,13$ | $2^{-8}$ | [Five and seven](prime_five_seven_middle.md), [eleven and thirteen](cofactors_11_13_middle.md) |
| Nine or fifteen | $2^{-17}$ | [Odd coset images](cofactors_9_15_middle_coset.md) |
| $17,19,21,23,29,31$ | $2^{-10}$ | [Fixed odd parts](solvable_odd_parts_17_19_21_23_29_31.md) |
| $25$ | $2^{-189}$ | [Prime-square comparison](prime_square_twenty_five_bridge.md) |
| $27$ | $2^{-21}$ | [Odd-part-27 comparison](cofactor_27_middle.md) |
| At least $33$ | $2^{-11}$ | [Larger odd parts](solvable_odd_parts_at_least_33.md) |

The six budgets sum to $b$. Let $N_m$ be the upper bound for all nonsolvable groups
below $2^m$ from the finite quotient and shell calculation.
[Nonsolvable subtotal](nonsolvable_m28.md)

The [odd-order envelope](odd_order_comparison.md) gives an absolute
upper $O_m$ for the sum over odd orders below $2^m$. The computation
evaluates its three families: mixed odd orders, composite prime powers,
and prime orders together with the trivial group. It maximizes the
cubic using its endpoint in the decreasing region and the Bernstein
coefficient cap on the complementary region.

## Restoring the prior interval

Let $A_m$ count the groups of orders below $2^m$ after excluding
order $2^{m-1}$. The exponent-28 computation gives $A_{28}<15H_{28}/64$.
To go from $A_{m-1}$ to $A_m$, restore order $2^{m-2}$ and add
the new interval $2^{m-1}<n<2^m$. The product with $C_3$ sends the
order-$2^{m-2}$ group classes injectively to order $3\cdot2^{m-2}$
because the Sylow 2-subgroup of each such product recovers the
original group. Thus
$$A_m\le A_{m-1}+2B_m+N_m+O_m+bH_m.$$
The exact computation starts with the certified upper at 28, applies
this inequality for four successive exponents, and compares the
result with $D_m$. Adding the excluded order gives the desired
strict inequality.
[Exponent-28 proof](order_268435456.md) · [Exact arithmetic computation](cumulative_29_32.py)
