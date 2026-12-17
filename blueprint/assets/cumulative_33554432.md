# The cumulative group-count comparison at m=25

For the number $g(n)$ of isomorphism classes of groups of order $n$,
$$
\sum_{1\le n<2^{25}}g(n)<g(2^{25}).
$$

Let $H$ be the Higman lower bound with quotient dimension sixteen and
Frattini dimension nine. First exclude order $2^{24}$ from the sum.
The [cumulative bound at $m=24$](cumulative_16777216.md) gives
$$
\sum_{\substack{1\le n<2^{24}\\ n\ne2^{23}}}g(n)<2^{777}<H/128.
$$
The map $P\mapsto P\times C_3$ on 2-groups of order $2^{23}$ is
injective on isomorphism types because $P$ is recovered as the
unique Sylow 2-subgroup. The [odd-part-three bound](cofactor_three_m25.md)
therefore gives $g(2^{23})\le g(3\cdot2^{23})<H/8$.
The [upper-half count](order_33554432.md) adds less than $37H/128$,
so the sum with order $2^{24}$ excluded is below $27H/64$.

The map $P\mapsto P\times C_2$ injects the groups of order $2^{24}$
into those of order $2^{25}$ by
[direct factor cancellation](order_4096.md). Every image has a
central involution outside its Frattini subgroup. The
[disjoint Higman family](cumulative_131072.md) excludes that property
and has more than $H/2$ types at dimensions $(16,9)$. It exceeds the
sum of all terms other than $g(2^{24})$. Adding the direct-product
image gives the strict cumulative comparison.

The [exact computation](order_comparison_33554432.py) compares the excluded sum
bound with the disjoint-family lower bound by rational arithmetic.
