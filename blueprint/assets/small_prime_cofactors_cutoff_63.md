# Odd parts five, seven, eleven and thirteen from exponent 63

For every $m\ge63$, groups of order below $2^m$ with odd part
$5,7,11$ or $13$ together number less than $g(2^m)/8$. Use the
[odd-part five and seven action estimates](small_prime_cofactor_action_weights.md)
and the finite low-rank kernel bounds in the
[cofactor-three comparison](cofactor_three_cutoff_62.md).

## The action weights for eleven and thirteen

Let $q=11$ or $13$. When either Sylow subgroup is normal, take the
2-kernel $P$ to be a Sylow 2-subgroup. The normal $C_q$ case has
at most $4^d$ actions at rank $d$, and the normal $P$ case has
at most $|\operatorname{GL}(d,2)|_q$ action classes. The standard
valuation formula bounds the latter by $2^{d/2}$ here. If $r$ is
the order of 2 modulo $q$ and $t=\lfloor d/r\rfloor$, then
$v_q(2^r-1)=1$ and $v_q(|\operatorname{GL}(d,2)|)=t+v_q(t!)$.
Use $q/(q-1)\le11/10$, $r\ge10$, and $\log_2q<4$. Thus
the combined weight is at most $2^{2d+1}$.

With neither Sylow subgroup normal, $P=O_2(G)$ and the quotient
has form $C_q\rtimes C_{2^j}$, with faithful cyclic action and
$1\le j\le v_2(q-1)$. This is the
[prime-cofactor quotient](prime_cofactor_uniform_331.md#extension-weights-for-a-fixed-kernel).
There is one nontrivial simple $C_q$-module over $\mathbb F_2$,
of dimension $r=10$ or $12$. Write $s\ge1$ for its multiplicity,
$f=d-rs$ for the fixed rank, $n=\log_2|P|$, and $w=n-d$.
Normalize the order-$q$ lift $c$ up to conjugacy, and choose the
lift $t$ of the Sylow 2 generator so that it sends $c$ to the
prescribed unit power. These actions and $t^{2^j}$ determine the
extension, as for five and seven.

On the moving rank, finite-field descent counts at most
$4\cdot2^{rs^2/2}$ semilinear maps at $j=1$ and
$4\cdot2^{3rs^2/4}$ at $j=2$. These are the ratios of the
linear group over $\mathbb F_{2^r}$ to the linear group over the
appropriate fixed field. For $j=1$, a fixed-block involution
with difference rank $k$ has at most $16\cdot2^{2k(f-k)}$
choices. Its allowed square lies in a space of rank $f-k$
modulo the Frattini subgroup. Summing the choice of squares
and completing the square in $k$ bounds the fixed-block count
and square count together by $2^{f^2/2+f/2+w+d+5}$.
For $j=2$ the fixed-block maps have nilpotent difference of
index at most four. Counting its flag gives at most
$(f+1)^3 2^{3f^2/4+6}$ maps. The fourth power has at most
$2^{f+w}$ choices.

At each marked linear pair the transposition or cyclic action
lifts have at most $2^{(f+s)w}$ choices. The difference of lifts
commutes with the order-$q$ action and is trivial on the
Frattini quotient. Its values on lifts of $f+s$ module
generators determine it. The order-$q$ choices cost at most
$2^{d/2}$ by Sylow conjugacy and the valuation above.

The loss from $d^2/2$ in the combined quadratic at $j=1$ is
$$L=rd s-r(r+1)s^2/2\ge(r-1)d/2.$$
This follows by concavity on $1\le s\le d/r$ and checking the
endpoints. It absorbs the extra linear cost $2d$. At $j=2$ the
quadratic loss from $3d^2/4$ is $(3/2)L$, which absorbs the
extra linear cost $(9/2)d$. In both cases $(f+s+1)w\le dw$.
This gives absolute weights at most
$$2^{d^2/2+dw+13}\quad(j=1),\qquad
  2^{3d^2/4+dw+13}\quad(j=2).$$

For the relative comparison at fixed kernel, the number of
ambient linear pair types is at most $(d+1)^2$ or $(d+1)^4$,
respectively. Only the moving multiplicity and the fixed-block
Jordan partition vary. The types split into at most
$[\operatorname{GL}(d,2):A]$ admissible orbits, where $A$ is the
image of $\operatorname{Aut}(P)$. The non-linear lifts including
the power $t^{2^j}$ cost at most $2^{(d-3)w+n-4}$ by the
bound $2^{(f+s)w+f+w}$ and $r\ge10$. These give the same relative
comparison as in the earlier proof for five and seven.

## Comparison for kernel exponents at least 57

For all four primes, use comparison shifts $b=3$ when a Sylow
subgroup is normal, $b=4$ when neither is normal and $j=1$, and
$b=5$ when $j=2$. These shifts ensure $n+b\le m$ for each
counted order, including eleven and thirteen.

At $d\le5n/8$ the common weight $W=2^{d^2/2+dw+13}$
is bounded by $2^{J(n+3)-n}$ after summing either the strict
nonsaturated or the saturated and binary-endpoint kernels.
The abelian kernels satisfy this by the partition bound.
The normal action weight is below $W$ for $n\ge57$, and the
$j=1$ weight is also at most $W$. For $j=2$, the increase over
$W$ is at most $d^2/4$ bits, which fits under
$J(n+5)-J(n+3)\ge4n^2/9$.

At $d>5n/8$, one has $d\ge36$ and $w\le3d/5$. Use the
[central extension comparison](frattini_extension_comparison.md)
with $b$ dimensions. At fixed $(n,d,b)$ its assigned weights
sum to at most $g(2^{n+b})$, and the weight per kernel is at
least $2^{b(D-2w-b)}/|A|$ for $D=d(d+1)/2\ge2w+b$.
For the normal case, use $|A|\le2^{d^2}$ and the normal
weight $2^{2d+1}$. The logarithmic gain is at least
$$d^2/2-d/2-6w-10\ge d^2/2-41d/10-10>d.$$
For $j=1$ and $j=2$, cancel the factor $|A|$ with the index in
the relative pair estimate. The corresponding gains are at least
$$\begin{aligned}
&d^2-dw+d-6w-12-2\log_2(d+1),\\
&3d^2/2-dw+3d/2-8w-21-4\log_2(d+1).
\end{aligned}$$
For $d\ge36$ use $\log_2(d+1)\le d/2$. Both gains are then at
least $d^2-dw-6w-12\ge2d^2/5-18d/5-12>d$. The second case
also uses $d^2/2-d/2-2w-9>0$. At fixed $d$ there are at most
$d+1$ possible $n$, and at most ten prime and quotient labels.
Adding both rank ranges gives a fraction at most
$$30\cdot2^{1-57}+10\sum_{d\ge36}(d+1)2^{-d}<1/16$$
of $g(2^m)$.

## Smaller kernels

For $n\le56$ use either $(n+1)2^{n^3/8}$ or the
[finite kernel table](unweighted_finite_kernels.tsv).
Each action weight has exponent at most $3n^2/4+13$.
The rounded-up maximum of the resulting exponents is 16283.
There are at most $10\cdot57<2^{10}$ terms, so their total has
exponent at most 16293. This is below $J(63)$ by 477 bits and
costs less than $g(2^m)/16$ from $m\ge63$. The
[arithmetic computation](small_prime_cofactors_cutoff_63.py) verifies
the coefficient and finite table comparisons. The two fractions
sum to less than $1/8$.
