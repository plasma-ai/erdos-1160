# Groups of odd part twenty-seven at exponents 26 through 64

For every $26\le m\le64$, the total number of groups of order
$2^a\cdot27<2^m$ with $a\ge1$ is below $K_m/2^{90}$,
where $K_m=\max(2^{J(m)},2^{\lfloor\log_2 H_m\rfloor})$.
Here $J(m)$ is the rational Higman exponent and $H_m$ is the
largest exact Higman class-two lower bound at order $2^m$.
These groups are solvable by Burnside's theorem. The
[exact computation](solvable_cofactor_27_uniform_lower.py) uses the
rank bounds from the [larger odd-part comparison](solvable_odd_parts_at_least_33.md).

## The quotient and its Sylow presentation

Write $P=O_2(G)$ and $\Gamma=G/P$, with a chosen Sylow $2$-subgroup
$T$ of $\Gamma$ of order $2^j$. Put $n=a-j$ and $d=d(P)$.
The Fitting subgroup $F$ of $\Gamma$ is a $3$-group and
$\Gamma/F$ embeds into $\operatorname{Out}(F)$.
The normal $3$-core of $\Gamma/F$ is trivial, so the quotient
also embeds in $\operatorname{GL}(d(F),3)$ by the odd-order
Frattini kernel. An order-three $F$ cannot leave a factor
of nine in that quotient, and a cyclic order-nine $F$ cannot
leave a factor of three in the linear image. Thus $F$ has
order 27 or is elementary abelian of order nine.

The Sylow $2$-subgroups $T$ embed into
$(C_8\rtimes C_2)\times C_2$, where the first involution
acts on the cyclic generator by cubing. This is a Sylow
$2$-subgroup of $\operatorname{GL}(3,3)$ by its order.
A subgroup whose projection to $C_8\rtimes C_2$ is injective
is cyclic or has two generators and three relations.
If the projection has a nontrivial kernel, the subgroup is
the direct product of its image and $C_2$. Hence a subgroup of
rank $r$ has a presentation with at most $r(r+1)/2$ relations,
and $c_T=\dim H^2(T,\mathbb F_2)-r\le3$. The computation enumerates
subgroups of the displayed group and records generator orders.
It chooses a tuple by adding elements of increasing order
until their images with the Frattini subgroup generate.
This gives a tuple of $r$ generators.

For the case $F=C_3^2$, put $U=\Gamma/F$. Its order is
$3\cdot2^j$ and its normal $3$-core is trivial.
There is no such subgroup $U$ of $\operatorname{GL}(2,3)$
for $j=0,1$, by Sylow's theorem. For $j=2$, project to
$\operatorname{PGL}(2,3)\cong S_4$ using the faithful action
on the four lines. If $U$ omits $-I$, its image is $A_4$,
but an elementary rank-two subgroup in $\operatorname{GL}(2,3)$
is diagonalizable and necessarily contains $-I$. If $U$ contains
$-I$, its projected group has order six, with normal Sylow
$3$-subgroup. The preimage of that subgroup has order six
and unique Sylow $3$-subgroup as well, contradicting the
trivial $3$-core of $U$.

For $j=3,4$, the groups $U$ are $\operatorname{SL}(2,3)$
and $\operatorname{GL}(2,3)$ respectively. The index-two group
is unique because the derived subgroup of $\operatorname{GL}(2,3)$
contains the elementary matrices. Conjugating a transvection
by $\mathrm{diag}(-1,1)$ inverts it, so its powers are commutators.
Those elementary matrices generate $\operatorname{SL}(2,3)$.
The central involution $-I$ acts without invariants on $F$.
Its cohomology on $F$ vanishes in positive degrees by coprimality.
The extension cohomology $H^2(U,F)$ therefore vanishes by the
Lyndon-Hochschild-Serre sequence, so each $U$ gives one quotient
type $\Gamma$. Their Sylow $2$-groups are $Q_8$ and
$C_8\rtimes C_2$, with generator order pairs $(4,4)$ and $(2,4)$.
For the latter use the involution and the product of the cyclic
generator with that involution.

## Absolute counts above the Sylow 2-subgroup

For a Sylow $2$-subgroup $S$ of order $2^a$ and rank $x$, mark a
projection onto $T$. There are at most $2^{jx}$ marks, and the
resulting kernel rank $d$ satisfies $x-d(T)\le d$ and $d\le n$.
The [half-binomial module bound](solvable_odd_parts_at_least_33.md#marked-sylow-and-kernel-bounds)
gives a type exponent $Cd$, where $C=\tfrac12\log_2 84$.
The full linear centralizer has order at most
$2^{d\min(d,x+c_T)}$ by the coinvariant bound. The outer lifts
cost at most $2^{d(n-d)}$. Sum over the Sylow ranks $x$ up to
$d+d(T)$ and take the smaller of that marked count and the
fixed-kernel estimate when both apply. The quotient count
uses the prime-power Fitting census in the
[large-odd-part argument](solvable_odd_parts_at_least_33.md#smaller-quotient-censuses).

## Faithful Fitting actions

The outer action on $P$ restricts to $F$. Write $W$ for its
kernel in $F$. If $W=1$, the action of an odd complement $F'$
is faithful on $P/\Phi(P)$. Its moving dimension $v$ is at
least six. For $|F|=27$ this follows from the $3$-parts of
$\operatorname{GL}(v,2)$ for $v\le5$. For $F=C_3^2$ the group's
four nontrivial binary simple types are indexed by character
lines in its dual, all of dimension two. The quotient
$\operatorname{SL}(2,3)$ or $\operatorname{GL}(2,3)$
is transitive on those lines. Thus the moving part contains
all four types in this case.

Count the odd Hall action up to $\operatorname{Aut}(P)$.
Since it has order 27, normalize its image into a fixed
Sylow $3$-subgroup and use at most three generators.
The usual linear valuation gives at most $2^{18d/5}$ maps.
Choose lifts of the $T$ generators normalizing $F'$.
The normalizer surjects onto $\Gamma$ by coprime complement
conjugacy, as in the [large-odd-part estimate](solvable_odd_parts_at_least_33.md#short-quotient-presentations-and-the-odd-normalizer).
The quotient dictates their action on $F'$. The possibilities
on $P$ therefore lie in cosets of its action centralizer.
On the Frattini quotient this gives at most
$2^{(d-v)^2+v^2/2}$ maps. Maximize over $6\le v\le d$
by taking the larger endpoint. Each chosen linear map
has at most $2^{d(n-d)}$ lifts to $\operatorname{Aut}(P)$.

There is a second bound per lift. A quotient generator of
order $o$ induces a linear map with order dividing $o$, since
its $o$th power acts by an inner automorphism of $P$.
The computation counts such maps exactly by Jordan block sizes
at most $o$. For each partition the conjugacy class size
is $|\operatorname{GL}(d,2)|$ divided by the module
centralizer, with the centralizer size determined by the
block multiplicities. This is the unipotent calculation
in the [odd prime quotient count](odd_cofactor_262144.py).
Take the better of this bound, with the same Frattini lift
cost, and the action centralizer bound.

When $j=3$ and $T$ has rank three it is elementary abelian.
It embeds into the automorphism group of $F$, so simultaneous
diagonalization over $\mathbb F_3$ forces $d(F)=3$ and
$F=C_3^3$. In its faithful binary action, the moving space
contains at least three distinct simple types of dimension two.
With multiplicities $m_i$ summing to $v/2$, its centralizer
has log order at most
$$
2\sum_i m_i^2\le 2((v/2-2)^2+2)=v^2/2-4v+12.
$$
Each quotient-generator lift is an involution on the
$F$-fixed space, of dimension $d-v$. Count its involutions
exactly there. On the moving space use the displayed
centralizer bound for the prescribed conjugation action.
This gives a smaller product before the $2^{d(n-d)}$
Frattini lift factor.

The actual odd Hall action and the actions of the chosen
lifts determine the outer action. For a fixed outer
action, restriction in $H^2$ to $T$ is injective, so values
on the presentation relators give at most $2^{nr(r+1)/2}$
extension classes. Thus summing the fixed-kernel weights
over ranks and quotients gives the absolute alternative.

## A kernel in the Fitting action

For any nontrivial $W$, its lift $W'$ in an odd complement
acts trivially on $P$. It is the unique complement to $P$
in a direct product, so it is normal in $G$. In the full
Fitting case $W=F$, the original group splits over its
normal odd Hall subgroup of order 27. There are fewer
than $2^7$ such Hall types and its automorphism group has
$2$-part at most $2^5$. Thus its split weight is at most
$2^{5x+7}$ over a fixed Sylow group. If $F=C_3^2$ is
proper, irreducibility over $\mathbb F_3$ means $W=F$.
Use the two quotient types above. The natural map
$G\to\Gamma\times_U(G/F')$ is an isomorphism, since
its kernel is $P\cap F'=1$ and the orders match.
Thus the additional data are precisely a marked
extension over $U$, with odd part three.
With trivial $F'$ action on $P$, the odd action factors
through $C_3$. Its exact
[order-three estimate](order_three_sylow_action.md)
gives at most $2^d$ choices over the kernel. The quotients
have odd index three after factoring out $F$, so the
corresponding marked count uses $\tfrac12\log_2 12$ in
place of $C$. The same unipotent generator and relator
counts give the absolute alternative.

If $F$ is full and $1<W<F$, its order is three or nine.
For order nine, the quotient has odd part three.
There are at most two kernel types, the $2$-part
of its automorphism group is at most 16, and one
order-three generator in its quotient can be sent to
at most 48 outer automorphisms. Restriction to the
cyclic Sylow $3$-subgroup gives at most nine cohomology
classes. Thus the extension multiplier is at most
$2^{4x+11}$. Use the [normal and neither-normal odd-part-three
counts](s3_cofactor_three_weights.md),
with $x\le d+1$ in the latter case.

For $|W|=3$, the quotient has odd part nine.
The action on $W'$ is determined by the Sylow $2$-generators,
with at most $2^x$ choices. Its degree-two cohomology
restricts to a group of order nine, giving at most
$3^3<2^5$ choices. Count the odd-part-nine quotients by their
core-free quotient over the normal odd Hall of order nine.
Its two possibilities are $C_9$ or $C_3^2$, with Sylow
$2$-quotient inside $C_2$ or $C_8\rtimes C_2$. For
each use the same generator-order and relator bounds,
now with Hall-action exponent at most $12d/5$.
Charge the additional extension weight using $x\le d+d(T)$.
The normal odd groups of odd part nine have split weight
at most $2^{4x+1}$ and are also included.

The computation sums the absolute counts on the exact sixteenth-bit
grid. The smallest gap from $\log_2 K_m$ is $725/8$ bits,
at $m=26$. All comparisons use the fixed-rank kernel tables
of the larger odd-part comparison.
