# The cumulative group-count comparison at m=27

For the number $g(n)$ of isomorphism classes of groups of order $n$,
$$
\sum_{1\le n<2^{27}}g(n)<g(2^{27}).
$$

Let $H$ be the Higman lower bound with quotient dimension seventeen and
Frattini dimension ten. Let $H_{26}$ be the bound with quotient dimension
seventeen and Frattini dimension nine. First exclude order $2^{26}$ from
the sum. The [cumulative bound at $m=26$](cumulative_67108864.md) gives
$$
\sum_{\substack{1\le n<2^{26}\\ n\ne2^{25}}}g(n)<3H_{26}/16<H/128.
$$
The map $P\mapsto P\times C_3$ on 2-groups of order $2^{25}$ is
injective on isomorphism types because $P$ is recovered as the unique
Sylow 2-subgroup. The [odd-part-three bound](cofactor_three_m27.md)
gives $g(2^{25})\le g(3\cdot2^{25})<H/32$. The
[upper-half count](order_134217728.md) adds less than $25H/128$,
so the sum with order $2^{26}$ excluded is below $15H/64$.

The map $P\mapsto P\times C_2$ injects the groups of order $2^{26}$
into those of order $2^{27}$ by [direct factor cancellation](order_4096.md).
Every image has a central involution outside its Frattini subgroup.
The [disjoint Higman family](cumulative_131072.md) excludes that
property and has more than $H/2$ types at dimensions $(17,10)$. It
exceeds the sum of all terms other than $g(2^{26})$. Adding the
direct-product image gives the strict cumulative comparison.

The [exact computation](order_comparison_134217728.py) compares the excluded sum
bound with the disjoint-family lower bound by rational arithmetic.
