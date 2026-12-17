# The cumulative group-count comparison at m=24

For the number $g(n)$ of isomorphism classes of groups of order $n$,
$$
\sum_{1\le n<16777216}g(n)<g(16777216).
$$

Use the [disjoint-family argument](cumulative_131072.md). The direct
product with $C_2$ injects the groups of order 8388608 into the groups
of order 16777216. The Higman construction with quotient dimension
fifteen and Frattini dimension nine gives more than $2^{777}$ types
with no central involution outside the Frattini subgroup. These types
are disjoint from the direct-product image.

The [exact cumulative computation](cumulative_16777216.py) adds the
[m=23 bound with order 4194304 excluded](cumulative_8388608.md),
the [unweighted rank bounds for order 4194304](order_12582912.md),
and the [count bounds above order 8388608](order_16777216.md).
The total is less than $2^{777}$. Adding the direct-product image
accounts for the remaining term $g(8388608)$.

The computation includes the four-worker upper-half enumeration, so it
also needs more than 8 GB of memory.
Run from the directory containing this file using Python 3.10 or later.

~~~sh
python3 -B cumulative_16777216.py
~~~
