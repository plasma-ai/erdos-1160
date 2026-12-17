# Action weights for odd parts five and seven

## The five quotient cases

Write $q=5$ or $7$, and use $n$ for the exponent of the 2-kernel $P$,
$d$ for its Frattini rank, and $w=n-d$. When at least one Sylow
subgroup is normal, take $P$ to be the Sylow 2-subgroup. Schur–Zassenhaus
makes each extension split. A normal subgroup of order $q$ admits at
most $4^d$ actions of $P$, since $|\operatorname{Aut}(C_q)|_2\le4$.
A normal $P$ admits at most $|\operatorname{GL}(d,2)|_q$ actions of
$C_q$ up to conjugacy. To see this, normalize the action into a fixed
Sylow $q$-subgroup of $\operatorname{Aut}(P)$ and use the 2-group kernel
of the Frattini action. The valuation formula
$$
v_q(|\operatorname{GL}(d,2)|)=t+v_q(t!),\qquad
t=\lfloor d/\operatorname{ord}_q(2)\rfloor,
$$
follows by lifting the exponent, since $v_q(2^{\operatorname{ord}_q(2)}-1)=1$
for both primes. It bounds the Sylow orders by $2^{3d/4}$ at five
and $2^{7d/6}$ at seven, using $5^5<2^{12}$ and $7<2^3$.
Thus for either $q$ the combined normal weight is at most $2^{2d+1}$.
The comparison shift is $b=3$, meaning $n+b\le m$.

When neither Sylow subgroup is normal, take $P=O_2(G)$. The
[prime-cofactor quotient argument](prime_cofactor_uniform_331.md#extension-weights-for-a-fixed-kernel)
gives $G/P=C_q\rtimes C_{2^j}$ with faithful cyclic action and
$1\le j\le v_2(q-1)$. Thus $b=j+3$ is four for either prime with
$j=1$ and five for $q=5,j=2$. The marked lifts $c,t$ can be chosen
so $c$ has order $q$ and $tct^{-1}=c^u$ for the given unit $u$ of
order $2^j$. Indeed $c$ exists by Schur–Zassenhaus and conjugacy of
the complements to $P$ in the preimage of $C_q$ permits adjusting $t$.
Let $\alpha$ and $\beta$ be the actions of $c,t$ on $P$. The two actions
and the value $y=t^{2^j}\in P$ determine the group, by adjoining
these generators and their actions to a presentation of $P$ along
with the three lifted quotient relations. The induced action of
$\alpha$ on $V=P/\Phi(P)$ is nontrivial. Otherwise it is trivial on
$P$ by the 2-group Frattini kernel, making the preimage of $C_q$
a direct product with $P$ and the Sylow $q$-subgroup normal in $G$.

## Absolute and conjugacy weights when neither Sylow subgroup is normal

Let $f$ be the dimension of the fixed block of $\alpha$ on $V$.
For $q=5$, the nontrivial block consists of $s\ge1$ copies of the
unique nontrivial irreducible, of degree four, so $f=d-4s$. The
operator $\beta$ is semilinear on the moving block for the field
automorphism of $\mathbb F_{16}$ of order $2^j$, and $\beta^{2^j}=1$
on $V$. Finite-field descent gives one conjugacy type of such a
semilinear map and a basis of fixed vectors over the field. Its
centralizer consists of matrices over the fixed field, so the
number of maps on the moving block is at most $2\cdot2^{2s^2}$
for $j=1$ and $4\cdot2^{3s^2}$ for $j=2$. Here the ratios are
$|\operatorname{GL}(s,16)|/|\operatorname{GL}(s,4)|$ and
$|\operatorname{GL}(s,16)|/|\operatorname{GL}(s,2)|$.
[Finite-field descent argument](prime_cofactor_uniform_331.md#one-bound-for-the-linear-module-types)

For $q=7$, the two cubic irreducibles are interchanged by inversion
on the character exponents, since the Frobenius orbits are
$\{1,2,4\}$ and $\{3,5,6\}$. They occur with equal multiplicity
$s\ge1$, and $f=d-6s$. The action of $\beta$ in one direction between
the blocks determines the other, because $\beta^2=1$ on $V$.
Transporting bases from the first block to the second classifies
these maps in a single linear type. For a fixed $\alpha$, the
number of possibilities for the map is at most
$|\operatorname{GL}(s,8)|\le2^{3s^2}$.

For fixed linear maps and a fixed lift of $\alpha$, two compatible
lifts of $\beta$ differ by an automorphism acting trivially on $V$
and commuting with $\alpha$. Such a difference is determined by
the images of lifts of generators of $V$ as a module for $\alpha$,
because the $\alpha$-translates of those lifts generate $P$. There
are $f+s=d-3s$ generators for $q=5$ and $f+2s=d-4s$ for $q=7$.
Each image has at most $2^w$ choices. Moreover $y$ is fixed by both
actions, since $t^{2^j}$ commutes with $c$ and $t$. At $j=1$ let
$k$ be the rank of the difference between $\beta$ and the identity
on the fixed block. Then $y$ has at most $2^{f-k+w}$ choices. At
$j=2$ we use $2^{f+w}$.

For a fixed $\alpha$, at $j=1$ the weighted contribution of the
involution on its fixed block and of $y$ is at most
$8\cdot 2^{f(f+1)/2+w}$. This is the involution count in the
[cofactor-fifteen proof](nonsolvable_cofactor_fifteen.md#extension-counts-above-a-fixed-2-group),
using $4\cdot 2^{2k(f-k)}$ choices at rank $k$ and summing with
$2^{-k}$. At $j=2$, the number of linear maps
$I+N$ on the fixed block with $N^4=0$ is at most
$$
(f+1)^3 2^{3f^2/4+6}.
$$
In fact the flag of kernels of $N,N^2,N^3,N^4$ with increments $c_i$
has at most $4^3 2^{\sum_{i<j}c_i c_j}$ choices for given increments,
by the Gaussian binomial bound. The map lowering that flag has
at most $2^{\sum_{i<j}c_i c_j}$ choices. The combined exponent is
$f^2-\sum_i c_i^2\le3f^2/4$ and the increments have at most $(f+1)^3$
choices. There are at most $(f+1)^3$ linear equivalence classes, one
for each permitted Jordan block partition.

For an absolute bound, normalize $\alpha$ into a fixed Sylow
$q$-subgroup and multiply the preceding factors. For $q=5,j=1$,
the loss from $d^2/2$ in the quadratic count on the two blocks is
$4ds-10s^2\ge4d-10$. For $q=7,j=1$, it is $6ds-21s^2\ge6d-21$.
For $q=5,j=2$, the loss from $3d^2/4$ is $6ds-15s^2\ge6d-15$.
These follow by concavity for $1\le s\le d/4$ or $d/6$, checking
$s=1$ directly when $d<7$ or $d<9$, respectively. Using the $q$-part
bounds above, the resulting exponents at $j=1$ are at most
$$
\frac12d^2+dw-\frac{11}{4}d-2w+12,\qquad
\frac12d^2+dw-\frac{13}{3}d-3w+21,
$$
for five and seven, respectively. Both are at most $d^2/2+dw+13$.
At $j=2$ the exponent is at most
$$
3d^2/4+dw-17d/4-2w+19+3\log_2(d+1)\le3d^2/4+dw+9,
$$
using $3\log_2(d+1)\le7d/4$ for $d\ge4$.

For a relative bound, count ambient linear equivalence types of the
entire pair instead. The moving multiplicity and the fixed-block
Jordan partition give at most $(d+1)^2$ types at $j=1$ and at most
$(d+1)^4$ at $j=2$. Let $A$ be the image of $\operatorname{Aut}(P)$
on $V$. Each ambient linear type splits into at most
$[\operatorname{GL}(d,2):A]$ $A$-orbits of compatible pairs.
For a fixed linear pair, the lifts of the order-dividing-$q$ action
$\alpha$ are conjugate under the Frattini kernel, by complement
conjugacy. Thus in counting groups above $P$, use one lift of
$\alpha$ per pair and multiply by the bounds on the lifts of $\beta$
and on $y$. In both cases these latter two factors are at most
$2^{(d-3)w+n-4}$ by $s\ge1$.
