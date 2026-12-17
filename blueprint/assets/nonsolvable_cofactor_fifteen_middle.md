# Nonsolvable odd part fifteen in the middle range

Write $g(k)$ for the number of isomorphism classes of groups of
order $k$. The cumulative number of nonsolvable groups of order
below $2^m$ and odd part 15 is less than $g(2^m)/256$ for every
$m\ge33$. The same bound holds for $8\le m\le19$.

By the [odd-part 15 extension calculation](nonsolvable_cofactor_fifteen.md),
the normal 2-core has quotient $A_5$ or $S_5$. The quotient
exponents are $b=6$ and $b=7$ respectively. The odd-order action
placed in a fixed Sylow subgroup has prime $p_b=5$ in both cases.
The power and commutator relators cost $j_bn$ bits before accounting
for the fixed space of the involution, with $j_6=1$ and $j_7=3$.

Use the [exact rank comparison](nonsolvable_cofactor_twenty_one_small.md)
with these parameters. The square-zero map sum and the central
Frattini extension weights are otherwise identical. The
[rational computation](nonsolvable_cofactor_fifteen_middle.py) verifies
the required bound for $8\le m\le19$ and $33\le m\le131$. The
largest bounds on the ratio are $15/8192$ at $m=8$ and
$3984277305838455850317/2^{80}$ at $m=33$, respectively.
Pass `125` to the compiled [rank generator](nonsolvable_cofactor_twenty_one_ranks.cpp)
and pipe its output to the computation.

For $m\ge132$, use the three estimates in the
[large-exponent proof](nonsolvable_cofactor_fifteen.md). For $n\le107$
the gap at $m=132$ is $82217/24>15$, so this part contributes less
than $g(2^m)/32768$. The low-rank part with $n\ge108$ contributes
at most $4\cdot2^{-107}g(2^m)<g(2^m)/32768$. For the high ranks,
replace $d/2$ by $\lfloor d/2\rfloor$ in the exponent and pair
$d=2k$ and $d=2k+1$. The ratio for this part is at most
$$
2\sum_{d\ge50}(2d+1)2^{-\lfloor d/2\rfloor}
=2\sum_{k\ge25}(8k+4)2^{-k}=\frac{424}{2^{24}}<\frac1{32768}.
$$
Their sum is less than $1/256$.
