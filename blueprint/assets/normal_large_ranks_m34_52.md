# High-rank normal Sylow counts for exponents 34 through 52

Consider groups of order $3\cdot2^{m-2}$ with either Sylow subgroup
normal. At $m=34$ count the groups whose Sylow 2-subgroup has Frattini
rank at least fifteen. At $35\le m\le52$ count ranks at least fourteen.
The upper bounds below use the
[disjoint class-two lower bound](cumulative_131072.md) $D_m$ for
$g(2^m)-g(2^{m-1})$, evaluated at a maximizing Higman rank.

| Exponent | Frattini ranks counted | Upper bound |
| --- | --- | --- |
| 34 | 15 through 32 | $D_{34}/2^{14}$ |
| 35 | 14 through 33 | $D_{35}/2^5$ |
| 36 | 14 through 34 | $D_{36}/2^{27}$ |
| 37 through 52 | 14 through $m-2$ | $D_m/2^{41}$ |

Fix a 2-group $P$ of Frattini rank $d$. If the Sylow 3-subgroup
is normal, the Sylow 2-subgroup is a complement and acts by one of
the $2^d$ maps $P\to C_2$. If $P$ is normal, a Sylow 3-subgroup is a
complement and its action is conjugate into a fixed Sylow 3-subgroup
of $\operatorname{Aut}(P)$. The Burnside basis theorem makes the kernel
of $\operatorname{Aut}(P)\to\operatorname{GL}(d,2)$ a 2-group. Thus the
second count is at most $|\operatorname{GL}(d,2)|_3$. Adding the two
counts allows overlap at the direct product.

The [fixed-multiplicity presentation count](ordinary_depth_fixed_multiplicity.md)
gives an upper log count $e(n,d)/4$ per Frattini rank for groups of
order $2^n$. The [integer computation](normal_large_ranks_m34_52.py)
regenerates these exponents and sums
$$
2^{\lceil e(m-2,d)/4\rceil}\bigl(2^d+|\operatorname{GL}(d,2)|_3\bigr)
$$
over the stated range of $d$. It compares each sum strictly with the
corresponding fraction of $D_m$ by exact integer arithmetic.

~~~sh
python3 -B normal_large_ranks_m34_52.py
~~~
