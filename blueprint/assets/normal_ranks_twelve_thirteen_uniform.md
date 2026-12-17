# Uniform normal Sylow bound for ranks twelve and thirteen

For every $m\ge30$, the groups of order $3\cdot2^{m-2}$ with a
normal Sylow subgroup and Sylow 2-subgroup of rank twelve or thirteen
contribute less than $1/256$ of the Higman lower bound $L_m$ for
$g(2^m)$. Use quotient rank $a=\lfloor(2m-1)/3\rfloor$ and
Frattini rank $w=m-a$ in the Higman construction.

The [integer computation](normal_ranks_twelve_thirteen_uniform.py) uses
[the direct rank recurrence](normal_rank_thirteen_m30.md) for
$30\le m\le39$. It then takes central quotients to reach $m=50$,
using at each step the largest valid cohomology exponent across the
rank and lower central profiles of the quotient.

In detail, let $P$ be a rank-$d$ group of order $2^{n+1}$, with
$d=12$ or $13$ and $n\ge d$. Its nontrivial normal Frattini subgroup
contains a central subgroup of order two. Quotienting by this subgroup
preserves generator rank. Over any rank-$d$ quotient $Q$ of order
$2^n$, at most $2^{\dim H^2(Q,\mathbb F_2)}$ central extensions occur.
The multiplicative normal Sylow weight depends only on $d$ and stays
constant along the rank-preserving comparison. If $k=\log_2|Q'|$,
then the tensor multiplier bound, even before its Jacobi losses,
gives

$$
\dim H^2(Q,\mathbb F_2)
\le \frac{(d-1)(n-k)}2+(d-1)k+d
\le (d-1)n-\frac{d(d-1)}2+d.
$$

For $d=12,13$ this is at most $12n-65$. With $n=m-2$, it bounds the
factor from $m$ to $m+1$ by $2^{12m-89}$.

## Growth of the Higman lower bound

Write $R=\binom{a+1}2$, $B_m=wR-a^2-w^2$, and $L_m=2^{B_m}C_m$.
The explicit Higman quotient gives

$$
C_m=\frac{\prod_{i=0}^{w-1}(1-2^{i-R})}
{\prod_{j=1}^{a}(1-2^{-j})\prod_{j=1}^{w}(1-2^{-j})}.
$$

For $m\ge30$ its numerator is greater than $1/2$ by the sum of
its missing factors, since $R>w$. Each denominator product is
greater than $1/4$, using its first two factors and
$1-\sum_{j\ge3}2^{-j}$ for the rest. Thus $1/2<C_m<16$ and
$L_{m+1}/L_m>2^{B_{m+1}-B_m-5}$.

For $m=3q,3q+1,3q+2$, the difference $B_{m+1}-B_m$ equals,
respectively, $2q^2-2q+1$, $2q^2-q$, and $2q^2+q-2$. Subtracting
$5+(12m-89)$ yields $2q^2-38q+85$, $2q^2-37q+72$, and
$2q^2-35q+58$. All three are positive and increasing for
$q\ge17$, and the last is also positive at $q=16$. Consequently
$L_{m+1}/L_m>2^{12m-89}$ for every $m\ge50$. Starting with the
finite bound at $m=50$, induction proves the stated inequality.

Run from the directory containing this file.

~~~sh
python3 -B normal_ranks_twelve_thirteen_uniform.py
~~~
