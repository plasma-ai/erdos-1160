# Groups of order 28697814

There are fewer than $2^{687}$ groups of order $2\cdot3^{15}$.

The Sylow 3-subgroup $P$ is normal and Cauchy's theorem supplies a complement
of order two. For a fixed $P$, the resulting semidirect products are counted
by at most the number of conjugacy classes of homomorphisms
$C_2\to\operatorname{Aut}(P)$. The image of a generator lies in a Sylow
2-subgroup of the automorphism group, so choose a fixed such subgroup and
count all its elements. If $d$ is the Frattini rank of $P$, the kernel of
$\operatorname{Aut}(P)\to\operatorname{GL}(d,3)$ is a 3-group. Thus the
number of choices is at most $|\operatorname{GL}(d,3)|_2$.

The rank bound in the [odd-order comparison](odd_order_comparison.md)
gives at most $3^{15d(15-d)/2}$ choices of $P$ at rank $d$.
Hence the total count is at most

$$
\sum_{d=1}^{15}3^{15d(15-d)/2}\prod_{i=1}^d (3^i-1)_2.
$$

The [exact computation](two_times_3_15.py) checks that this integer is below
$2^{687}$.
