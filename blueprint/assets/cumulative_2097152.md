# The cumulative group-count comparison at m=21

For the number $g(n)$ of isomorphism classes of groups of order $n$,
$$
\sum_{1\le n<2097152}g(n)<g(2097152).
$$

The [exact computation](cumulative_2097152.py) uses the
[disjoint-family argument](cumulative_131072.md).
Taking a direct product with $C_2$ injects the groups of order
1048576 into the groups of order 2097152. The Higman construction
with quotient dimension thirteen and Frattini dimension eight
counts a disjoint family of groups with no central involution
outside the Frattini subgroup.

The computation adds the [sum at m=20 with order 524288 excluded](cumulative_1048576.md),
the unweighted [rank bounds for order 524288](order_1572864.md), and the
[sum for orders strictly between 1048576 and 2097152](order_2097152.md).
The sum is below $2^{495}$, and the disjoint-family lower bound is
above $2^{498}$. The direct-product image supplies the contribution
of $g(1048576)$.
