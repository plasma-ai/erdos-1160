# The cumulative group-count comparison at m=23

For the number $g(n)$ of isomorphism classes of groups of order $n$,
$$
\sum_{1\le n<8388608}g(n)<g(8388608).
$$

Use the [disjoint-family argument](cumulative_131072.md). The direct
product with $C_2$ injects the groups of order 4194304 into the
groups of order 8388608. The Higman construction with quotient
dimension fifteen and Frattini dimension eight produces a disjoint
family with no central involution outside the Frattini subgroup.
That family has more than $2^{674}$ types.

The [exact computation](cumulative_8388608.py) sums the
[m=22 bound with order 2097152 excluded](cumulative_4194304.md),
the [unweighted rank bounds for order 2097152](order_6291456.md),
and the [new count bounds above order 4194304](order_8388608.md).
This totals fewer than $2^{674}$ types. The direct-product image
supplies the remaining contribution of $g(4194304)$.
