# Solvable group counts with a large odd part

Write $g(n)$ for the number of groups of order $n$ up to isomorphism, and
$S(n)$ for the corresponding count of solvable groups. Let $b(n)$ be the
odd part of $n$. For every one of the following pairs $(\theta,m_0)$ and every
integer $m\ge m_0$,
$$
\sum_{\substack{n\le 2^m\\ b(n)\ge 2^{\theta m}}}S(n)<g(2^m).
$$

| $\theta$ | $m_0$ |
| --- | --- |
| $1/3$ | 38 |
| $1/4$ | 51 |
| $1/5$ | 103 |
| $1/6$ | 630 |

## An upper bound for fixed Sylow ranks

For each prime $p\mid n$, write $e_p=v_p(n)$, $d_p$ for the rank of a Sylow
$p$-subgroup, $\lambda_p=\log_2p$ and $w_p=e_p\lambda_p$. Let
$F(a,d)=ad(a-d)/2$. We will bound the logarithm of the number of solvable
groups with these specified ranks by the potential
$$
\sum_p\lambda_p F(e_p,d_p)
+\sum_p\lambda_p\binom{e_p+1}{2}
+\sum_{p<q}\frac{w_pw_q}{\min(\lambda_p,\lambda_q)}
+3\log_2 n.
$$

Remove a minimal normal elementary abelian subgroup $V$ of dimension $r$ in
characteristic $p$. Fix a quotient $H$ and one Sylow $p$-subgroup $P$ of $H$,
of order $p^a$ and rank $d$. Its preimage $E$ is a Sylow $p$-subgroup of the
extension. Set $L=V\cap\Phi(E)$ and write $\dim L=r-s$. The rank of $E$ is
$d+s$, as $\Phi(E)$ surjects onto $\Phi(P)$. The ranks at the other primes
are unchanged. Choose a Hall $p'$-subgroup $K$ of $H$ using solvability.
The subgroups $P$ and $K$ generate $H$, since their product has its order.

First conjugate the action of $K$ on $V$ to one representative for each
isomorphism class of its representations. By Maschke's theorem there are
at most $|K|^r$ such representations. In fact the semisimple algebra
$\mathbb F_p[K]$ has at most $|K|$ simple modules up to isomorphism. Encode
the multiplicities of an $r$-dimensional module as a sorted list of its
simple summands, padded to length $r$ with the trivial module. Reading
until the cumulative dimension is $r$ determines the original list.

Conjugate the full action and extension along with the Hall action.
The count below allows every flag after this conjugation, whether or not
the Hall subgroup preserves it.

The action of $P$ preserves $L$ and is trivial on $V/L$, since $V/L$ embeds
in the elementary abelian group $E/\Phi(E)$. Choose a full invariant flag
inside $L$ and extend it through $V/L$. A $p$-group acting in characteristic
$p$ admits an invariant full flag with trivial one-dimensional factors.
For a fixed flag, $L$ is the flag member of dimension $r-s$ and all images of
the $d$ generators of $P$ lie in the upper unipotent group acting trivially
on $V/L$. This group has order $p^{(r-s)(r+s-1)/2}$. The number of flags of
$V$ is $|\mathrm{GL}(r,p)|/[(p-1)^r p^{\binom r2}]\le p^{\binom{r+1}2}$.

Fix an action of $H$ and the choice of $L$. Restriction of the extension
class to $H^2(P,V)$ is injective, by restriction and corestriction and the
fact that $[H:P]$ is prime to $p$. The rank-based presentation in the
[odd-order comparison](odd_order_comparison.md) gives a presentation of $P$
on $d$ generators with at most $d(2a+1-d)/2$ relators. Each relator has
exponent sums zero modulo $p$ because these generators are independent in
$P/\Phi(P)$. Consequently each relator evaluated on lifts lies in
$\Phi(E)\cap V=L$. Its value, together with the chosen action, specifies
the restricted extension as in the elementary abelian extension count.

Combining these choices, the base-two logarithm of the extension multiplier
is at most
$$
r\log_2|K|+\lambda_p\binom{r+1}2
+\frac{\lambda_p}{2}(r-s)d(2a+r+s-d).
$$
The change in the first term of the potential covers the last term here.
Indeed twice the available change in $F$, less $(r-s)d(2a+r+s-d)$, equals
$$
s\bigl[(a+r)(a+r-s)-d(d+2r-s)\bigr]\ge sr(r-s)\ge0,
$$
using $d\le a$ and $0\le s\le r$. The change in the second term of the
potential covers the flag count. The change from the pair terms covers
$r\log_2|K|$ because the new mass at $p$ is $r\lambda_p$ and
$1/\min(\lambda_p,\lambda_q)\ge1/\lambda_p$.

Induct on the order, summing over $p,r,s$ and the quotient. For a fixed
target rank profile and $p,r,s$, the quotient rank profile is prescribed.
The linear term of the potential supplies a factor $p^{-3r}$ for each
summand. Their sum is at most
$$
\sum_{p,\,r\ge1}(r+1)p^{-3r}
\le\frac{128}{49}\left(\frac18+\int_2^\infty x^{-3}\,dx\right)
=\frac{32}{49}<1.
$$
Here $\sum_{r\ge1}(r+1)z^r\le2z/(1-z)^2$ and $p^{-3}\le1/8$.
The trivial group starts the induction.

## Comparison with powers of two

Put $X=\log_2n$, $B=\log_2b(n)$, $A=X-B$, and $\rho=84/53<\log_2 3$.
The sum over rank profiles adds at most $X$ to the exponent, since the
number of profiles is at most $\prod_p e_p\le2^{\sum_p e_p}\le2^X$.
Using $F(e,d)\le e^3/8$ and adding the square and pair terms gives
$$
\log_2 S(n)\le \frac{A^3+B^3/\rho^2}{8}
+\frac{A^2}{2}+AB+\frac{B^2}{2\rho}+\frac{9X}{2}.
$$
The odd-prime square and pair terms combine into at most $B^2/(2\rho)$,
since all their denominators are at least $\rho$. If $X\le m$ and
$B\ge\theta m$, substitute $t=B/X$ and enlarge $X$ to $m$, keeping $t$
fixed. The coefficients of the cubic, quadratic and linear in $X$ are
nonnegative. The resulting function of $t$ is convex on $[0,1]$ for
$m\ge21$. Its second derivative is at least
$3m^3/(4\rho^2)-(1-1/\rho)m^2>0$.

The maximum over $t\in[\theta,1]$ is at one of the endpoints. For each
endpoint the gap between the explicit Higman lower exponent and the bound
after adding $m$ for the number of orders is
$$
\left[\frac2{27}-\frac{(1-t)^3+t^3/\rho^2}{8}\right]m^3
-\left[\frac{17}{18}-\frac{(1-1/\rho)t^2}{2}\right]m^2
-\left(\frac{11}{2}-\frac29\right)m-2.
$$
Both leading coefficients are positive and these gaps divided by $m^2$ increase with $m$. Positivity at every listed $m_0$ follows by exact rational substitution. The Higman exponent $2m^3/27-4m^2/9+2m/9-2$ is a lower exponent for $g(2^m)$. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)
