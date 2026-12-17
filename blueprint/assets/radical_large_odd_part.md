# Group counts with a large odd part and an arbitrary solvable radical

Write $g(n)$ for the number of isomorphism classes of groups of order $n$,
and $b(n)$ for the odd part of $n$. The following bounds include all
nonsolvable groups in the stated range. For each row and every integer
$m\ge m_0$,
$$
\sum_{\substack{n\le 2^m\\ b(n)\ge 2^{m/k}}}g(n)<\frac{g(2^m)}4.
$$

| $k$ | $m_0$ |
| --- | --- |
| 3 | 75 |
| 4 | 90 |
| 5 | 180 |
| 6 | 1220 |

## Extensions over a fixed quotient by the solvable radical

For $Q$ with trivial solvable radical, let $g_Q(n,\mathbf d)$ count groups
of order $n$ with quotient $Q$ by their solvable radical and with Sylow
Frattini ranks $\mathbf d=(d_p)$. Write $e_p=v_p(n)$, $X=\log_2 n$, and
$\lambda_p=\log_2 p$. Extend the rank profile by $d_p=0$ at primes not
dividing $n$. Set $F(e,d)=ed(e-d)/2$. The upper bound is
$$
g_Q(n,\mathbf d)\le 2^{T(n,\mathbf d)},
\quad T(n,\mathbf d)=
\sum_p\lambda_p\left(F(e_p,d_p)+\frac{e_p^2}4+\frac{e_p}2\right)
+\frac{X^2}3+3X.
$$

If the radical is trivial, the corresponding count is at most one.
Otherwise remove a minimal nontrivial normal subgroup $V$ contained in
the radical. It is elementary abelian of order $p^r$, and the quotient
$H=G/V$ has the same quotient $Q$ by its radical. The kernel $V$ becomes
an irreducible $\mathbb F_p[H]$-module. Every such module is a quotient
of the regular module by applying the group algebra to a nonzero
vector. The Jordan–Hölder theorem therefore bounds the number of
isomorphism types of these modules by $|H|$. When $p=2$ and $r=1$,
there is only the trivial action. We select one representative of each
module isomorphism type, since coordinate changes on $V$ give
isomorphic groups.

Fix a module and fix a Sylow $p$-subgroup $P$ of $H$ with order $p^a$
and rank $d$. For its preimage $E$ in $G$, put $L=V\cap\Phi(E)$ and
write $\dim L=r-s$. The rank of $E$ is $d+s$ because the map $E\to P$
sends $\Phi(E)$ onto $\Phi(P)$. The other Sylow ranks stay fixed. The
number of subspaces $L$ of the indicated dimension is at most
$p^{r^2/4+r/2}$. Indeed, the Gaussian coefficient is at most
$4p^{s(r-s)}$, which proves the bound for $r\ge4$. For $r=1$ it is one,
for $r=2$ it is at most $p+1\le p^2$, and for $r=3$ it is at most
$p^2+p+1\le p^3$. The factor four follows from
$\prod_{i\ge1}(1-p^{-i})^{-1}<4$, using the first two factors of the
product and bounding the rest by $1-\sum_{i\ge3}2^{-i}$.

For fixed action, $H^2(H,V)\to H^2(P,V)$ is injective. Corestriction
after restriction multiplies by $[H:P]$, which is prime to $p$. The
$P$-extension with marked kernel and quotient is specified by the values
of the relators in any fixed presentation of $P$ on a minimal generating
set. The rank presentation uses at most $d(2a+1-d)/2$ relators. All
relators have exponent sums divisible by $p$ in each generator because
the generators map to a basis of $P/\Phi(P)$. Their values on lifts
therefore lie in $L$. To see that the values specify the extension,
adjoin the kernel with its specified action and impose the lifted
relators. The resulting presentation surjects onto the given extension,
and its order is at most $|V||P|$ because the kernel copy is normal and
its quotient is $P$.
[Brown, Lectures on the Cohomology of Groups, §3](https://pi.math.cornell.edu/~kbrown/papers/cohomology_hangzhou.pdf)

Consequently, for given $p,r,s,H$ the extension multiplier is at most
$$
M\,p^{r^2/4+r/2+(r-s)d(2a+1-d)/2},
$$
where $M=1$ for $(p,r)=(2,1)$ and $M=|H|$ otherwise. The change in
$F$ covers the relator term. In fact twice the change in $F$, less
$(r-s)d(2a+r+s-d)$, is
$$
s\bigl[(a+r)(a+r-s)-d(d+2r-s)\bigr]\ge sr(r-s)\ge0,
$$
using $d\le a$. The change in $e_p^2/4+e_p/2$ covers $r^2/4+r/2$.
If $M=|H|$, then $r\lambda_p\ge3/2$, and the change in $X^2/3$ is at
least $2r\lambda_p\log_2|H|/3\ge\log_2 M$. The linear term leaves
$p^{-3r}$ for the sum over $p,r,s$. This sum is less than one since
$$
\sum_{\substack{p\text{ prime}\\ r\ge1}}(r+1)p^{-3r}
\le\frac{128}{49}\left(\frac18+\int_2^\infty x^{-3}\,dx\right)
=\frac{32}{49}.
$$
The fixed final ranks and $p,r,s$ prescribe the quotient ranks, so
induction on $n$ proves the bound on $g_Q(n,\mathbf d)$.
[Rank presentation and corresponding solvable count](solvable_large_odd_part.md)

## Counting radical-free quotients

A group $Q$ with trivial solvable radical has a socle $S$ that is a
product of nonabelian simple groups. Its centralizer in $Q$ is trivial.
Indeed a nontrivial centralizer would contain a minimal normal subgroup
of $Q$ and intersect $S$, whereas $C_Q(S)\cap S=Z(S)=1$. Thus the
conjugation action puts $Q$ between $\operatorname{Inn}(S)$ and
$\operatorname{Aut}(S)$. For fixed $S$, count all subgroups of
$\operatorname{Out}(S)$ of order at most $2^{m-\ell}$, where
$\ell=\log_2|S|$.

The classification of finite simple groups and the order formulas give
at most $40e2^e$ nonabelian simple groups of order at most $2^e$. The
alternating groups give at most $2^e$ choices. In each of the 16 Lie
type families, the rank and field order admit at most $e2^e$ choices
since the order is at least $q^j$ for rank $j$ over a defining field of
order $q$, by the defining-characteristic part of the order formula.
There are another 26 sporadic choices and the Tits group. The bound is
generous enough to include the small-rank identifications.
[Gorenstein, Lyons and Solomon, The Classification of the Finite Simple Groups, Number 3](https://doi.org/10.1090/surv/040.3)

List the simple factors of $S$ as $S_1,\ldots,S_t$. Each has order at
least 60, so $t\le\ell/5$. The integers $e_i=\lceil\log_2|S_i|\rceil$
are at least six and sum to at most $6m/5$. The number of ordered lists
of such integers is at most $2^{6m/5}$, including the empty list. For a
given list the product of the bounds $40e_i2^{e_i}$ is at most
$2^{14m/5}$, since $\log_2(40e)\le 4e/3$ for $e\ge6$. This bounds the
number of socle types by $2^{4m}$.

Every $S_i$ admits a pair of generators, so specifying their images
bounds $|\operatorname{Aut}(S_i)|$ by $|S_i|^2$. Since $S_i$ is
centerless we have $|\operatorname{Out}(S_i)|\le |S_i|$. Automorphisms
of $S$ permute the isomorphic simple direct factors and otherwise act
on the factors individually. It follows that
$$
\log_2|\operatorname{Out}(S)|
\le \ell+\log_2(t!)\le\ell(1+\log_2 m/5).
$$
A subgroup of order at most $2^{m-\ell}$ can be specified by an ordered
list of at most $\lfloor m-\ell\rfloor$ generators, padded with identities.
The number of possibilities is at most $2^{(m-\ell)\ell(1+\log_2 m/5)}$.
Taking the maximum over $\ell$ proves that the total number of $Q$ of
order at most $2^m$ is bounded by
$$
2^{4m+(m^2/4)(1+\log_2 m/5)}.
$$
[Guralnick and Kantor, Probabilistic Generation of Finite Simple Groups](https://pages.uoregon.edu/kantor/PAPERS/gkfinal.pdf)

## Explicit comparison

For $n\le2^m$, set $a=v_2(n)$ and $B=\log_2 b(n)$. The number of Sylow
rank profiles is at most $\prod_{p\mid n}e_p\le 2^m$. Use
$F(e,d)\le e^3/8$, $\sum_p\lambda_p e_p^2\le m^2$, and put $\rho=84/53<\log_2 3$, using $2^{84}<3^{53}$. Then
$$
\sum_{p\text{ odd}}\lambda_p e_p^3
=\sum_{p\text{ odd}}\frac{(\lambda_p e_p)^3}{\lambda_p^2}
\le B^3/\rho^2.
$$
The cube of the sum bounds the sum of cubes.
Combining all estimates gives
$$
\log_2 g(n)\le
\frac{a^3+B^3/\rho^2}{8}
+\left(\frac56+\frac{\log_2 m}{20}\right)m^2+\frac{17m}{2}.
$$
For $B\ge m/k$, the cubic term is at most
$\frac18((m-B)^3+B^3/\rho^2)$. This function of $B$ is convex, so the
maximum on $[m/k,m]$ occurs at an endpoint. Summing over the at most
$2^m$ orders adds $m$ to the logarithmic bound.

The lower bound $\log_2 g(2^m)\ge J(m)$ with
$J(m)=2m^3/27-4m^2/9+2m/9-2$ follows from the Higman construction.
Write $\delta_k=2/27-\max\{(1-1/k)^3+1/(\rho^2k^3),1/\rho^2\}/8$.
It suffices that
$$
\delta_k > \frac{23}{18m}+\frac{\log_2 m}{20m}
+\frac{167}{18m^2}+\frac{4}{m^3}.
$$
The right side decreases for $m\ge3$. At each $m_0$ use $\lceil\log_2 m_0\rceil$ for the logarithm and check the strict comparison with rational arithmetic. The four values of $\delta_k$ in order are $4117/169344$, $222853/10838016$, $204821/21168000$, and $18359/12192768$. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)
