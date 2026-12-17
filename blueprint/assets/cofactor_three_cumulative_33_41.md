# Cumulative odd part three at exponents 33 through 41

For $33\le m\le41$, the number of groups of order below $2^m$
and odd part three is less than $H_m/16$, where $H_m$ is the
largest Higman lower bound for $g(2^m)$ over the possible
Frattini ranks. This combines the finite upper-half comparisons
with the earlier cumulative bound.

The [exponent-32 comparison](cumulative_29_32.md)
bounds the total over orders below $2^{32}$ other than $2^{31}$
by $D_{32}\le H_{32}$. In particular the odd-part-three
contribution below $2^{32}$ is less than $H_{32}$.

For each $33\le k\le41$, the single order in the upper half
with odd part three is $3\cdot2^{k-2}$. The
[comparison through exponent 37](cofactor_three_m33_37.md)
and the [next four comparisons](cofactor_three_m38_41.md)
each give an upper bound $H_k/32$ for that order. Each stated
Higman comparator is at most the maximum used here.

Consequently at exponent $m$ the cumulative upper is
$$H_{32}+\frac1{32}\sum_{k=33}^m H_k.$$
The [exact computation](cofactor_three_cumulative_33_41.py) evaluates
the largest Higman lower bounds as rational numbers and checks
that the sum is below $H_m/16$ at all nine exponents.
