# A finite nonsolvable count for odd parts above 1024

Let $g(k)$ count isomorphism classes of groups of order $k$.
For $44\le m\le102$, the total number of nonsolvable groups of
order below $2^m$ with odd part greater than $1024$ is below
$g(2^m)/256$.

## The absolute estimate

Write the group order as $2^a h$, with $h$ odd, and put
$B=\log_2 h$, $b=\lceil B\rceil$, and $x=a+b$.
Set $\rho=84/53<\log_2 3$ and $\gamma=9/4<\log_2 5$.
At least two distinct odd primes divide $h$, since a nonabelian
simple composition factor has even order and its order cannot
have only two prime divisors. At least one of the odd primes
is at least five.

Write $\lambda_p=\log_2 p$ and $e_p=v_p(2^a h)$. If $u=\lambda_p e_p$
for one $p\ge5$, then $\gamma\le u\le b-\rho$. The odd cubic term
has the bound
$$
\sum_{p\text{ odd}}\lambda_p e_p^3
 \le \frac{(b-u)^3}{\rho^2}+\frac{u^3}{\gamma^2}
 \le C_b
 :=\max\left(\frac{(b-\gamma)^3}{\rho^2}+\gamma,\
             \rho+\frac{(b-\rho)^3}{\gamma^2}\right).
$$
The first inequality uses the fact that the cube of a sum
bounds the sum of the cubes. The second takes the maximum of
a convex function at the two endpoints. Also
$\sum_p\lambda_p e_p^2\le a^2+b^2/\rho$ by the same argument
with squares.

Fix the quotient $Q$ by the solvable radical. Use the
[fixed-quotient rank induction](radical_large_odd_part.md#extensions-over-a-fixed-quotient-by-the-solvable-radical)
with exponent $T(n,\mathbf d)$. Its exponent can be reduced by
the constant $X_Q^2/3+3X_Q$, where $X_Q=\log_2|Q|$.
At the base of the induction the group equals $Q$, so
$T(|Q|,\mathbf d)$ is at least this constant. Every induction
step compares differences of the exponent and thus preserves
this subtraction.

Put $s=\lceil X_Q\rceil$.
The [radical-free quotient census](radical_large_odd_part.md#counting-radical-free-quotients)
bounds the number of such quotients in this band by
$2^{4s+(1/4+\log_2 s/20)s^2}$. Subtract $(s-1)^2/3+3(s-1)$
to get the band contribution to the quotient part of the
exponent,
$$
\left(-\frac1{12}+\frac{\log_2 s}{20}\right)s^2
    +\frac53s+\frac83.
$$
This expression increases for $s\ge6$. Here $6\le s\le x$
because a nonsolvable group has order at least 60. Summing
over at most $x$ bands adds at most $\log_2 x$ to the
exponent. Maximizing each cubic rank contribution, including
the even one, and summing rank profiles as in the cited
induction gives the absolute exponent
$$
A(a,b)=
\frac{a^3+C_b}{8}+\frac{a^2+b^2/\rho}{4}
+\left(\frac14+\frac{\log_2 x}{20}\right)x^2
+\frac{37}{6}x+\frac83+\log_2 x.
$$
The coefficient $37/6$ includes $3$ from $T$, $1/2$ from the
prime exponent terms, $1$ from the number of rank profiles,
and $5/3$ from the quotient bands.

## Counting above a fixed Sylow subgroup

Let $S$ be a Sylow 2-subgroup of $G$, put $P=O_2(G)$ and
$Q'=G/P$, and write $|Q'|=2^j h$, $n=a-j$.
The [2-core bound](simple_order_balance.md)
gives $j\le8B/5-3/2$. Also $j\ge2$. In fact an odd group is
solvable, and a group with Sylow 2-subgroup of order two has
a normal odd complement by Burnside's normal-complement theorem.
The number of quotients $Q'$ of a fixed order $2^j h$ is at
most $2^{A(j,b)}$.

For fixed $S,Q'$ use the
[fixed-Sylow encoding](all_group_moderate_odd_part.md#a-fixed-sylow-encoding).
For $d_0=d(P)$, any linear module extending the prescribed
Sylow action on $P/\Phi(P)$ is a summand of a fixed
$hd_0$-dimensional induced module. Over $\mathbb F_2$ the
only one-dimensional module is the trivial one. Thus the
induced module has at most $M=\lfloor hd_0/2\rfloor$
distinct nontrivial indecomposable summands. A candidate
module uses at most $k=\lfloor d_0/2\rfloor$ of them with
multiplicity, and its trivial multiplicity is determined
by its dimension. There are at most $\binom{M+k}{k}$
choices.

When $k=0$ this binomial is one. Otherwise
$\binom{M+k}{k}\le(3(M+k)/k)^k$ since $\mathrm e<3$.
The function $y\log(3(h+1)d_0/(2y))$ increases on
$0<y\le d_0/2$, and $M+k\le(h+1)d_0/2$. The number of
module types is therefore at most $(3(h+1))^{d_0/2}$.
The earlier bound $(hd_0+1)^{d_0}$ remains available.

The projection, linear maps, lifts of their actions and
extension data are otherwise counted as in the fixed-Sylow
encoding. Bounding $d_0$ by $n$ and the rank of $S$ by $a$
gives the extension exponent
$$
ja+n\left(n+\min\left(b+\log_2(n+1),\
                    \tfrac12\log_2(3(2^b+1))\right)\right).
$$
Multiply by the number of $S$ and $Q'$, using the finite
2-group table for $S$. Sum over $j$, and take the smaller
of this bound and the absolute estimate at $(a,b)$.

## Finite comparison

A shell $(a,b)$ contains $2^{b-2}$ possible odd parts. For an order below $2^m$ we have $a+b\le m$. The [integer computation](nonsolvable_large_shells.py) rounds each exponent up, sums the bounds against the exact Higman construction, and checks that the sum is less than $g(2^m)/256$ for $44\le m\le102$. The least bit-length gap after summing the shells is 12. The cutoff $m=43$ fails this test. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

~~~sh
python3 -B nonsolvable_large_shells.py
~~~
