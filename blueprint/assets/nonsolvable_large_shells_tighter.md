# A tighter finite quotient census for nonsolvable groups

Write $g(k)$ for the number of isomorphism classes of groups of order
$k$. For every $25\le m\le102$, the number of nonsolvable groups of
orders below $2^m$ with odd part greater than $1024$ is below
$g(2^m)/256$.

## The fixed-quotient base

For a group of order $n$ with Sylow Frattini ranks $\mathbf d$, let
$T(n,\mathbf d)$ be the exponent in the
[fixed-quotient induction](radical_large_odd_part.md#extensions-over-a-fixed-quotient-by-the-solvable-radical).
Fix the quotient $Q$ by the solvable radical and set $X_Q=\log_2|Q|$.
At the base $n=|Q|$, there is at most one group, and it has the Sylow
ranks of $Q$. Every other step depends on differences of $T$.
Consequently we can subtract any constant bounded above by $T$ at
that base. With $e_p=v_p(|Q|)$ and $\lambda_p=\log_2 p$, we have
$\sum_p\lambda_pe_p^2\ge X_Q+2$ because $v_2(|Q|)\ge2$, and
$\sum_p\lambda_pe_p=X_Q$. Combining the resulting bound for the
prime-exponent terms with $X_Q^2/3+3X_Q$ gives the subtraction
$$
D_Q=\frac{X_Q^2}3+\frac{15X_Q}4+\frac12.
$$
Indeed $Q$ is nonsolvable, so a Sylow $2$-subgroup of order one or
two is excluded by the odd-order or normal-complement theorem,
as in the [original shell comparison](nonsolvable_large_shells.md).

## Census by quotient order

Put $s=\lceil X_Q\rceil$. The socle $S$ has $t\ge1$ nonabelian
simple factors $S_i$. Write $\ell=\log_2|S|$ and
$e_i=\lceil\log_2|S_i|\rceil$. Each $e_i\ge6$ and
$\ell\ge(59/10)t$ since $60^{10}>2^{59}$. Thus
$\sum_i e_i\le\ell+t\le69s/59$. To count the ordered size lists,
set $z=2^{-1/2}$. The sum of the weights $z^{e_i}$ for a single
entry is $z^6/(1-z)<1/2$. The sum of the weights $z^{\sum_i e_i}$
over all finite lists is therefore below two. Every list used here
has weight at least $2^{-69s/118}$, so there are at most
$2^{1+69s/118}$ size lists.

The [radical-free quotient census](radical_large_odd_part.md#counting-radical-free-quotients)
bounds the number of simple types with order at most $2^{e_i}$ by
$40e_i2^{e_i}\le 2^{7e_i/3}$. Consequently the number of socles is
at most $2^{1+391s/118}$. The same census shows that $Q$ embeds into
$\operatorname{Aut}(S)$ and contains $\operatorname{Inn}(S)$ there.
For a fixed $S$, the logarithm of the number of subgroups of
$\operatorname{Out}(S)$ of order at most $2^{s-\ell}$ is at most
$$
(s-\ell)(\ell+\log_2(t!)).
$$
Here the factor $t!$ bounds the permutations of the simple factors,
and the product of their outer automorphism group orders is bounded
by $2^\ell$. A padded generator list of length $\lfloor s-\ell\rfloor$
specifies each subgroup. Let $W(s)$ be the maximum of the displayed
quadratic over $1\le t\le\lfloor10s/59\rfloor$ and
$(59/10)t\le\ell\le s$. For each $t$, the maximum occurs at
$(s-\log_2(t!))/2$ clipped to that interval. The computation first rounds
up $\log_2(t!)$ and then takes the maximum, which only increases it.

For a nonsolvable group of order $2^a h$, with $h$ odd, write
$B=\log_2 h$, $b=\lceil B\rceil$ and $x=a+b$. Its quotient bands
satisfy $6\le s\le x$. Since $X_Q>s-1$, the weighted number of
quotients in the $s$-th band, with weight $2^{-D_Q}$, is bounded
above by $2^{E_s}$, where
$$
E_s=1+\frac{391s}{118}+W(s)
    -\frac{(s-1)^2}3-\frac{15(s-1)}4-\frac12.
$$
The sum of $2^{\max(0,\lceil E_s\rceil)}$ over these bands is an
integer upper bound for the total weighted quotient count. Its bit
length $L(x)$ bounds the logarithm of that count from above.

## Absolute and fixed-Sylow shell bounds

Retain $\rho=84/53$, $\gamma=9/4$ and the odd cubic bound $C_b$
from the [original shell comparison](nonsolvable_large_shells.md#the-absolute-estimate).
For each odd prime divisor $p$ of $h$, the rank-count factor is
at most $e_p=v_p(h)$. For every positive integer $e$ we have
$e^3\le3^e$. This holds at $e=1,2,3$ and follows thereafter by
induction using $(1+1/e)^3\le(4/3)^3<3$. Thus the odd rank
profiles number at most $2^{B/3}$, and the even rank has at most
$a$ choices. In the induction exponent the prime-linear terms
and the global linear term together cost $7x/2$ bits. The resulting
absolute exponent for nonsolvable groups of any fixed order in
the shell is
$$
\frac{a^3+C_b}{8}+\frac{a^2+b^2/\rho}{4}
 +\frac{x^2}3+\frac{7x}2+\frac b3+\log_2a+L(x).
$$

Use this exponent both for the absolute bound and for the quotients in the [fixed-Sylow bound](nonsolvable_large_shells.md#counting-above-a-fixed-sylow-subgroup). The computation takes the smaller upper bound in each shell, multiplies by $2^{b-2}$ for its possible odd parts, and sums over $a+b\le m$. It compares this integer upper bound with the exact Higman lower bound. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

These commands use [`nonsolvable_large_shells_tighter.py`](nonsolvable_large_shells_tighter.py).

~~~sh
python3 -B nonsolvable_large_shells_tighter.py
~~~
