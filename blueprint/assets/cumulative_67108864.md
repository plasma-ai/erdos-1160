# The cumulative group-count comparison at m=26

For the number $g(n)$ of isomorphism classes of groups of order $n$,
$$
\sum_{1\le n<2^{26}}g(n)<g(2^{26}).
$$

Let $H$ be the Higman lower bound with quotient dimension seventeen and
Frattini dimension nine. Let $H_{25}$ be the bound with quotient
dimension sixteen and Frattini dimension nine. First exclude order
$2^{25}$ from the sum. The
[cumulative bound at $m=25$](cumulative_33554432.md) gives
$$
\sum_{\substack{1\le n<2^{25}\\ n\ne2^{24}}}g(n)<27H_{25}/64<H/128.
$$
The map $P\mapsto P\times C_3$ on 2-groups of order $2^{24}$ is
injective on isomorphism types because $P$ is recovered as the
unique Sylow 2-subgroup. The [odd-part-three bound](cofactor_three_m26.md)
gives $g(2^{24})\le g(3\cdot 2^{24})<H/128$.
The [upper-half count](order_67108864.md) adds less than $11H/64$,
so the sum with order $2^{25}$ excluded is below $3H/16$.

The map $P\mapsto P\times C_2$ injects the groups of order $2^{25}$
into those of order $2^{26}$ by
[direct factor cancellation](order_4096.md). Every image has a
central involution outside its Frattini subgroup. The
[disjoint Higman family](cumulative_131072.md) excludes that property
and has more than $H/2$ types at dimensions $(17,9)$. It exceeds the
sum of all terms other than $g(2^{25})$. Adding the direct-product
image gives the strict cumulative comparison.

The [exact computation](order_comparison_67108864.py) compares the excluded sum
bound with the disjoint-family lower bound by rational arithmetic.
