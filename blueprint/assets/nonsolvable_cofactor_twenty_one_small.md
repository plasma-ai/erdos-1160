# Nonsolvable odd part twenty-one at small exponents

Write $g(k)$ for the number of isomorphism classes of groups of
order $k$. For $8\le m\le85$, the number of nonsolvable groups
of order below $2^m$ and odd part 21 is less than $g(2^m)/256$.
For $m<8$ the count is zero. Together with the
[large-exponent comparison](nonsolvable_cofactor_twenty_one.md),
the same bound holds through exponent 331.

Use the two quotient choices and the involution data from the
[quotient and extension calculation](nonsolvable_cofactor_twenty_one.md#extensions-above-a-fixed-kernel).
For a kernel $P$ of order $2^n$ and Frattini rank $d$, put $w=n-d$.
Write ${A\brack B}_2$ for a Gaussian binomial. The exact number
of square-zero maps of rank $k$ on an elementary abelian group
of rank $d$ is
$$
{d\brack k}_2\prod_{i=0}^{k-1}(2^{d-k}-2^i).
$$
Choose the image first, then a surjection onto it from the
quotient by the image. Multiplying this number by $2^{n-k}$
counts the possibilities for the action and the square relator
at this rank, apart from the lifting factor $2^{dw}$. Thus the
number of extensions by the quotient with ceiling exponent $b$
is at most
$$
M_b(n,d)=|\operatorname{GL}(d,2)|_{p_b}\,2^{dw+j_b n}
\sum_{k=0}^{\lfloor d/2\rfloor}2^{-k}{d\brack k}_2
\prod_{i=0}^{k-1}(2^{d-k}-2^i),
$$
where $(p_8,j_8)=(7,2)$ and $(p_9,j_9)=(3,3)$.

For $n\ge20$, use the [fixed-rank kernel table](equivariant_tower_rank_dp_20_98.tsv),
which applies the [finite kernel calculation](middle_solvable_shells.md#an-exact-finite-upper-bound-on-g2n)
to one rank at a time. For $n<20$, use the elementary rank bound
$nd(n-d)/2$. Round the resulting exponent up to obtain $U(n,d)$.

An absolute bound on this term divided by $g(2^m)$ is $2^{U(n,d)}M_b(n,d)/2^{L(m)}$, where $2^{L(m)}$ is an integer power of two bounded by the Higman lower bound. The [rational computation](nonsolvable_cofactor_twenty_one_small.py) computes it by taking the largest floor logarithm among the five values ${\binom{d'+1}{2}\brack m-d'}_2/|\operatorname{GL}(d',2)|$ with $|d'-\lfloor2m/3\rfloor|\le2$. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

There is a second bound when $D=\binom{d+1}{2}\ge2w+b$. The
[central Frattini extension estimate](frattini_extension_comparison.md)
gives weight at least
$$
\frac{{D-w\brack b}_2}{|\operatorname{GL}(d,2)|{w+b\brack b}_2}
$$
to each kernel of rank $d$. The sum of these weights is at most
$g(2^{n+b})\le g(2^m)$ whenever $n+b\le m$. Thus a relative bound
for the term is $M_b(n,d)$ divided by this weight.

The computation rounds every candidate bound upward to a multiple of
$2^{-80}$, takes the smaller available bound in each cell, and sums
over $(b,n,d)$. It includes at most two groups with trivial kernel.
The largest resulting upper ratio is $1/8192$ at $m=8$.
