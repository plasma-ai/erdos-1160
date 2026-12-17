# All prime odd cofactors at least five from comparison exponent 331

For every integer $m\ge331$, all groups of order $2^a q<2^m$ with
$q\ge5$ an odd prime together contribute less than $g(2^m)/8$.
The argument permits either Sylow subgroup to be nonnormal. The
[exact computation](prime_cofactor_uniform_331.py) checks the low-rank
estimates and the numerical cutoff.

Write $J(m)=2m^3/27-4m^2/9+2m/9-2$. The parameter choice in the Higman construction gives $g(2^m)\ge2^{J(m)}$ for every $m\ge6$. We use $n$ for the exponent of the 2-kernel, $d$ for its Frattini rank, and $w=n-d$. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

## One bound for the linear module types

For an odd prime $q$ and $j\ge1$, consider $\Gamma=C_q\rtimes C_{2^j}$
with faithful cyclic action on $C_q$. There are at most $(d+1)2^d$
linear equivalence classes of $d$-dimensional representations of
$\Gamma$ over $\mathbb F_2$, uniformly in $q,j$.

Let $f$ be the order of $2$ modulo $q$. The nontrivial simple
$\mathbb F_2C_q$-modules have dimension $f$ and are indexed by the
$(q-1)/f$ Frobenius orbits in the nonzero character exponents. The
generator $t$ of $C_{2^j}$ acts on these orbits by multiplication
by a unit $u$ of order $2^j$ modulo $q$ (or by its inverse,
according to the conjugation convention). For an orbit of length
$l$, choose a basis on one isotypic component and use its images by
$t$ to give bases on the others. The operator $t^l$ on the first
component is semilinear over $\mathbb F_{2^f}$ for the automorphism
induced by $u^l\in\langle2\rangle$. This automorphism has order
$k=2^j/l$ and the semilinear operator has $k$th power the identity.

Such an operator $\beta$ has a basis of fixed vectors over the
field. If their span is proper, let a nonzero field-linear
functional $\lambda$ vanish on that span. For every vector $v$ and
scalar $x$, the vector $\sum_{i=0}^{k-1}\beta^i(xv)$ is fixed, so
$\sum_i \sigma^i(x)\lambda(\beta^i(v))=0$. The independence of
distinct field automorphisms forces $\lambda(v)=0$ for all $v$.
This contradiction proves the fixed-basis assertion and gives one
equivalence type for each multiplicity on this orbit. On the
trivial $C_q$-component the generator $t$ is unipotent and its
Jordan partition determines its type.

For a fixed total dimension $M$ of nontrivial components, the
multiplicity data, padded to a list of length $\lfloor M/f\rfloor$,
have at most $[1+(q-1)/f]^{\lfloor M/f\rfloor}\le2^M$ options,
using $q\le2^f-1$. The trivial part has at most $2^{d-M}$ Jordan
partitions. Summing over $M$ proves the bound, which is at most
$2^{2d}$ also when $d=0$.

## Extension weights for a fixed kernel

If a Sylow subgroup is normal, take $P$ to be a Sylow 2-subgroup
and put $n=a$ and $b=\lceil\log_2q\rceil$. When the Sylow $q$-subgroup
is normal, Schur–Zassenhaus gives a semidirect product with action
$P\to\operatorname{Aut}(C_q)$. Images of $d$ generators in the
cyclic Sylow 2-subgroup of $\operatorname{Aut}(C_q)$ give at most
$2^{bd}$ actions. When $P$ is normal, conjugate the action of $C_q$
into a fixed Sylow $q$-subgroup of $\operatorname{Aut}(P)$. The
kernel of the Frattini action is a 2-group, so the order of this
Sylow $q$-subgroup is at most the $q$-part of
$|\operatorname{GL}(d,2)|$. For $f=\operatorname{ord}_q(2)$ and
$k=\lfloor d/f\rfloor$, lifting the exponent gives
$$
v_q(|\operatorname{GL}(d,2)|)=k v_q(2^f-1)+v_q(k!).
$$
The base-two logarithm of the $q$-part of $|\operatorname{GL}(d,2)|$
is at most $kf+k\log_2 q/(q-1)\le2d$.
Thus both normal cases combined have weight at most $2^{bd+1}$.
Here $n+b\le m$ and $b\ge3$.

If neither Sylow subgroup is normal, take $P=O_2(G)$ and $j=a-n$.
Burnside's theorem gives solvability of $G$, so the quotient $G/P$
has an elementary abelian minimal normal subgroup. Since its
normal 2-core is trivial, this normal subgroup is a Sylow
$q$-subgroup of order $q$. A Sylow 2-subgroup $T$ of $G/P$
is a complement by Schur–Zassenhaus. Its kernel of action on
$C_q$ is normal in $T$ and centralizes $C_q$, so it is normal in
$G/P$ and must be trivial. Hence $T$ embeds into the cyclic group
$\operatorname{Aut}(C_q)$ and has order $2^j$. Here $j\ge1$ since
otherwise $P$ would be a normal Sylow subgroup. For a given $q,j$
the quotient is isomorphic to the group $\Gamma$ with faithful
action used above. Put $b=j+\lceil\log_2q\rceil$, so $n+b\le m$
and $b\ge4$. There are at most $2^{2d}$ linear types.
[Burnside's theorem](https://doi.org/10.1112/plms/s2-1.1.388)

If $A$ is the image of $\operatorname{Aut}(P)$ on its Frattini quotient,
the resulting number over $P$ is at most

$$
[\operatorname{GL}(d,2):A]2^{dw+n+2d}.
\tag{1}
$$

The marked lifts are $c$ of order $q$ and $t$ chosen to conjugate
$c$ to $c^u$. Conjugacy of the complements of $P$ in
the preimage of $C_q$ permits this choice. The two actions on $P$
and the value $t^{2^j}\in P$ determine the group by the resulting
presentation. Each ambient linear conjugacy class splits into at
most $[\operatorname{GL}(d,2):A]$ classes under $A$. For a fixed
linear class representative the lift of the action of $c$ is
unique modulo conjugacy in the Frattini kernel, by complement
conjugacy. The action of $t$ then has at most $2^{dw}$ lifts and
its power has at most $2^n$ values.

## Kernels of order at most $2^{4m/5}$

The [rank-specific kernel count](odd_order_comparison.md#a-bound-by-frattini-rank-for-prime-powers)
at fixed $(n,d)$ is at most $2^{nd(n-d)/2}\le2^{n^3/8}$. For
$n\le4m/5$, the cubic exponent is at most $8m^3/125$. In the normal case the additional exponent
$bd+1$ is at most $m^2/4+1$. In the neither-normal case, dropping
$|A|$ in (1) gives the additional exponent $nd+n+2d\le n^2+3n$.
In both cases it is at most $16m^2/25+12m/5+1$.

The number of parameter tuples in both cases is at most
$2(m+1)^3 2^m\le2^{4m+1}$. Thus the total exponent is at most
$8m^3/125+16m^2/25+32m/5+2$. At $m\ge331$ it is smaller than
$J(m)-5$. The difference divided by $m^2$ is increasing in this
range, so the comparison follows from its value at $331$. These
kernels contribute less than $g(2^m)/32$.

## Large kernels of rank at most $5n/8$

Take $n>4m/5$, so $n\ge265$. Put $W(P)=2^{d^2/2+dw+13}$.
The [strict low-rank array proof](low_rank_strict_nonsaturation.md)
and [saturated low-rank count](low_rank_saturated.md) give

$$
\sum_{[P]:\,d\le5n/8} W(P)\le3\cdot2^{-n+J(n+3)}.
\tag{2}
$$

The strict proof bounds the sum with this weight directly.
The saturated bound $2^{J(n)-2n/9+1}$ and the at most $2^n$
abelian types each give the same estimate $2^{-n+J(n+3)}$ after
using $W(P)\le2^{55n^2/128+13}$. The gaps from $J(n+3)-n$ are
positive at $n=265$. After division by $n^2$, both gaps increase,
since the cubic coefficients are nonnegative and the linear and
constant coefficients are negative.

For the normal weight, at $b=3$ one has
$3d+1\le \log_2 W(P)-6$, because $d^2/2+dw\ge nd/2$.
For the neither-normal weight, its logarithm before division by
$|A|$ exceeds $\log_2 W(P)$ by at most $25n^2/128+9n/4-13$.
At $b=4$ the increment $J(n+4)-J(n+3)$ is
$2n^2/9+2n/3-4/27$. The difference between it and this excess
is greater than eight for every $n\ge265$. In both comparisons,
each additional unit of $b$ increases the Higman exponent by
more than $d+2$ for $n\ge265$. Thus in either case the fixed-kernel
weight is at most

$$W(P)2^{J(n+b)-J(n+3)-2b}.$$

Combined with (2), each choice of quotient parameters contributes
at most $3\cdot2^{-n-2b}g(2^{n+b})$. For a fixed $b$ there are at
most $2^b$ normal parameters and $2^b$ neither-normal parameters.
For the latter sum $2^{b-j}$ over $j\ge1$.
[Direct product cancellation](order_4096.md) gives $g(2^{n+b})\le g(2^m)$.
The bound as a fraction of $g(2^m)$ is at most
$6\sum_{n\ge265}2^{-n}\sum_{b\ge3}2^{-b}<1/32$.

## Large kernels of higher rank

Now $n>4m/5$, $d>5n/8$, so $d\ge166$, $w\le3d/5$ and
$b\le n/4\le2d/5$. Apply the
[weighted central extension comparison](frattini_extension_comparison.md)
with $D=d(d+1)/2$. For a fixed $(n,d,b)$, the total weighted
lower count at order $2^{n+b}$ is at least the sum of
$2^{b(D-2w-b)}/|A|$ over the kernel types. The required dimension
inequality $D\ge2w+b$ holds under these bounds.

In the normal case, using $|A|\le 2^{d^2}$, the logarithm of the
ratio of this weight to the fixed-kernel multiplier is at least

$$
b[(1/2-1/b)d^2-d/2-2w-b]-1
\ge b(d^2/6-21d/10)-1\ge bd.
$$

In the neither-normal case, the $|A|$ factor cancels in (1),
and the gain is at least

$$
b[(1/2-1/b)d^2-dw/b+d/2-2w-b-(n+2d)/b]
\ge b(d^2/10-2d)\ge bd.
$$

For each $d$ there are at most $d+1$ choices of $n$ and at most
$2^{b+1}$ quotient choices in both cases for each $b$. Thus the
fraction from these ranks is bounded by
$2\sum_{d\ge166}(d+1)\sum_{b\ge3}2^{-b(d-1)}<1/32$.
The three fractions sum to less than $1/8$.

The composite odd parts and the exponents $25\le m<331$ remain
outside this bound.
