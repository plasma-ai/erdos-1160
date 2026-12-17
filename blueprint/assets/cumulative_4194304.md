# The cumulative group-count comparison at m=22

For the number $g(n)$ of isomorphism classes of groups of order $n$,
$$
\sum_{1\le n<4194304}g(n)<g(4194304).
$$

Use the [disjoint-family argument](cumulative_131072.md). The direct
product with $C_2$ injects the groups of order 2097152 into the
groups of order 4194304. The Higman construction with quotient
dimension fourteen and Frattini dimension eight produces a disjoint
family with no central involution outside the Frattini subgroup.
That family has more than $2^{583}$ types.

The [exact computation](cumulative_4194304.py) sums the
[m=21 bound with order 1048576 excluded](cumulative_2097152.md),
the [unweighted rank bounds for order 1048576](order_3145728.md),
and the [new count bounds above order 2097152](order_4194304.md).
This totals fewer than $2^{579}$ types. The direct-product image
supplies the remaining contribution of $g(2097152)$.
