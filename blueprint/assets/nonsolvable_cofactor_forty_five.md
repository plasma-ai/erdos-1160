# Nonsolvable groups of odd part forty-five

Write $g(k)$ for the number of isomorphism classes of groups of
order $k$. For every $0\le m\le272$, the nonsolvable groups
of order below $2^m$ and odd part 45 number less than $g(2^m)/1024$.

## Quotients by the normal 2-core

Put $P=O_2(G)$, $Q=G/P$, and let $R$ be the solvable radical of $Q$.
The socle of $Q/R$ is a single nonabelian simple factor $T$. Each
such factor has two distinct odd prime divisors by the odd-order
theorem and Burnside's $p^a q^b$ theorem, so the odd part of its
order is 15 or 45. A second factor would exceed 45. The
[simple-order bound](simple_order_balance.md) gives
$2|T|_2\le45^{6/5}<128$, hence $|T|\le1440$. The simple-group
census in this range gives $T=A_5$ or $A_6$.
[Breuer's simple-group census](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

If $T=A_6$, then $R$ has 2-power order and is trivial since
$O_2(Q)=1$. The radical-free group embeds in $\operatorname{Aut}(A_6)$,
which has outer quotient $C_2^2$. This gives $A_6$, the three
index-two overgroups $S_6$, $\operatorname{PGL}_2(9)$ and $M_{10}$,
and $\operatorname{Aut}(A_6)$ itself.
[ATLAS, $A_6$ and its automorphism groups](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A6/)

If $T=A_5$, then $Q/R$ is $A_5$ or $S_5$, so $R$ has odd part 3.
Its Fitting subgroup is $O_3(R)=C_3$ because $O_2(R)=1$ and a
nontrivial solvable group has a nontrivial Fitting subgroup.
The Fitting subgroup is self-centralizing in $R$, so $R$ embeds
modulo $C_3$ in $\operatorname{Aut}(C_3)=C_2$. Thus $R=C_3$ or $S_3$.
A normal subgroup $S_3$ splits as a direct factor by conjugation,
since it is centerless and every automorphism is inner. If $R=C_3$,
the action of $A_5$ is trivial and the action of $S_5$ is trivial
or the sign action. For each of these actions $H^2(Q/R,C_3)=0$.
Restriction to a Sylow $C_3=\langle(123)\rangle$ is injective by
its index prime to 3, and its image is invariant under the normalizer.
The normalizing element $(12)(45)$ inverts $(123)$ and acts trivially
on the coefficients. It acts by inversion on
$H^2(C_3,C_3)=C_3$, leaving no nonzero invariant. Thus the cases
are $A_5\times C_3$, $S_5\times C_3$, the semidirect product
$C_3\rtimes S_5$ using sign, $A_5\times S_3$, and $S_5\times S_3$.

The multiplicities at quotient sizes 180, 360, 720 and 1440 are
bounded by $1,4,4,1$. The corresponding ceiling exponents $b$ are
$8,9,10,11$. For a kernel of order $2^n$, its term occurs only if
$n+b\le m$.

## Extension weights

Let $P$ have Frattini rank $d$ and put $w=n-d$. Write
$L_d=|\operatorname{GL}(d,2)|$ and $L_{d,p}=|\operatorname{GL}(d,2)|_p$.
Let $I_d$ count square-zero endomorphisms of a vector space of
dimension $d$ over $\mathbb F_2$. Let $I_d^*$ be the same sum with
weight $2^{-k}$ at rank $k$, using the
[exact involution count](nonsolvable_cofactor_twenty_one_small.md).
For an involution generator $x$, its induced action is $I+N$ on
the Frattini quotient. At rank $k$ there are at most $2^{n-k}$
values for $x^2$, since $x$ fixes this relator. Thus the combined
factor for its action and square relator is $2^{dw+n}I_d^*$.

An order-three lift or an order-five lift can be put into a fixed
Sylow subgroup of the indicated prime in $\operatorname{Aut}(P)$.
The Sylow subgroup embeds in $\operatorname{GL}(d,2)$. The same
transfer of the kernel marking works for two commuting order-three
lifts at once, obtained by splitting the preimage of $C_3^2$.
For any unmarked action with specified Frattini image the lifts
cost at most $2^{dw}$. Actions and the relator values determine the
extension by the [presentation argument](nonsolvable_cofactor_twenty_one.md#extensions-above-a-fixed-kernel).

Let $C_d$ count matrices $z$ with $z^3=1$ and let $Y_d$ count
pairs $(z,s)$ satisfying $z^3=s^2=1$ and $szs^{-1}=z^{-1}$ over
$\mathbb F_2$. On the moving space of $z$ of dimension $2j$ the
map $s$ is a semilinear involution over $\mathbb F_4$. Such an
involution is conjugate over $\mathbb F_4$ to field conjugation.
Indeed, if $\omega\in\mathbb F_4$ satisfies $\omega^2+\omega=1$,
the fixed vectors $v+sv$ and $\omega v+\omega^2sv$ span $v$ over
$\mathbb F_4$. One can therefore choose an $\mathbb F_4$-basis of
fixed vectors. The centralizer of field conjugation is
$\operatorname{GL}(j,2)$. For $f=d-2j$ this gives the exact counts
$$
C_d=\sum_{j=0}^{\lfloor d/2\rfloor}
 \frac{L_d}{L_f|\operatorname{GL}(j,4)|},
\qquad
Y_d=\sum_{j=0}^{\lfloor d/2\rfloor}\frac{L_d I_f}{L_fL_j}.
$$

| Quotient | Extension bound over a fixed kernel |
| --- | --- |
| $A_5\times C_3$ | $I_d^* L_{d,3}^2 2^{dw+3n}$ |
| $A_5\times S_3$ | $I_d^* L_{d,3}^2 2^{dw+5n}$ |
| $A_6$ | $I_d^*L_{d,5}2^{dw+3n}$ |
| $S_5\times C_3$, $C_3\rtimes S_5$ | $I_d^*L_{d,5}C_d 2^{2dw+5n}$ |
| $S_5\times S_3$ | $I_d^*L_{d,5}Y_d 2^{3dw+9n}$ |
| $S_6$ | $I_d^*L_{d,5}2^{dw+4n}$ |
| $\operatorname{PGL}_2(9)$ | $I_d^*L_{d,3}2^{dw+4n}$ |
| $M_{10}$ | $L_{d,3}L_d2^{dw+3n}$ |
| $\operatorname{Aut}(A_6)$ | $I_d^*L_d2^{2dw+6n}$ |

For $A_5\times C_3$, use ATLAS generators $x,y$ for $A_5$ and a
generator $t$ of the radical. Fix the relators $y^3,t^3,[y,t]$
by splitting over $\langle y,t\rangle$. The remaining relators
are $x^2,(xy)^5,[x,t]$. For $A_5\times S_3$ take $x$ to be the
pair of the standard $A_5$ involution and the $S_3$ reflection.
Use the same split pair $y,t$ and, in addition to their three fixed
relators, use $x^2,(xy)^{10},[(xy)^5,x],[(xy)^5,y]$ and the
inversion of $t$ by $x$. These present the group. Killing $t$
gives at most 120 elements since $(xy)^5$ is then central of
order at most two and quotienting by it gives $A_5$. The presented
group has order at most 360, and surjects onto the intended group.

For the $S_5$ products and the sign extension, use ATLAS generators
$x,y$ of orders 2 and 4, choose an order-five lift of $xy$, and
choose an order-three lift of $t$. For $R=C_3$, the unresolved
relators are $x^2,y^4,[x,y]^3$ and the two conjugations of $t$.
For $R=S_3$ they are $x^2,y^4,[x,y]^3$, the reflection square,
the inversion relation, and four commutations with $x,y$.
The Frattini actions of the radical pair satisfy the inversion
relations even when the relator lifts do not have trivial values.
[ATLAS, $A_5$ and $S_5$ presentations](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A5/#presentations)

For $A_6$, $S_6$ and $\operatorname{PGL}_2(9)$, use the ATLAS
presentations on an involution and a second generator. Fix the
order-five lift of the product in $A_6$, the order-five lift of
the second generator in $S_6$, and the order-three lift of the
second generator in $\operatorname{PGL}_2(9)$. For $M_{10}$ use
the ATLAS presentation on $g,h$ and take lifts of $h$ and $gh^4$,
with the latter of order three. These lifts determine the lift
of $g$, and one relator is fixed out of four. For $\operatorname{Aut}(A_6)$
use the ATLAS generators with an involution first and six relators.
[ATLAS, $A_6$ and its overgroup presentations](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A6/#presentations)

## Comparison with the power of two

The [exact computation](nonsolvable_cofactor_forty_five.py) first uses
the weights above for $8\le m\le52$ with the
[rank-specific absolute and relative bounds](nonsolvable_cofactor_twenty_one_small.md).
It includes ten possible groups with trivial kernel, even when
some quotient orders exceed the cutoff. The largest resulting
upper ratio is $5/8192$ at $m=8$. For $m<8$ there are no groups
with this odd part by the quotient census.

For the larger exponents use $I_d^*\le8\cdot2^{d(d-1)/2}$,
$I_f\le8\cdot2^{f^2/2}$, $L_{d,3}\le2^{6d/5}$, and
$L_{d,5}\le2^{3d/4}$. The formulas for $C_d,Y_d$ give
$C_d\le16(d+1)2^{2d^2/3}$ and $Y_d\le512(d+1)2^{5d^2/6}$,
using $L_j\ge 2^{j^2}/4$. For the first bound minimize
$f^2+2j^2$ at fixed $f+2j=d$. For the second minimize
$f^2/2+j^2$. Maximizing the resulting extension exponents over
$0\le d\le n$ gives the following bounds. Put
$\ell(n)=\operatorname{bitlength}(n+1)$.

| $b$ | Upper logarithm of the fixed-kernel extension count |
| --- | --- |
| 8 | $n^2/2+49n/10+3$ |
| 9 | $7n^2/6+69n/10+7+\ell(n)$ |
| 10 | $27n^2/20+37n/4+12+\ell(n)$ |
| 11 | $3n^2/2+6n+3$ |

For example, the quadratic for $S_5\times S_3$ is
$4d^2/3+3d(n-d)$, with maximum $27n^2/20$. All other cases
follow by the same substitution or a maximum at $d=n$.

The computation multiplies these counts by the finite upper bound on $g(2^n)$ and sums over $n\le264$ and the indicated quotients. It compares with the Higman lower exponent $J(m)$. The minimum exponent gap is $25/2$ at $m=54$ for $53\le m\le275$. By $m=275$ all these terms occur, so monotonicity extends the bound $g(2^m)/4096$ for these kernels to all $m\ge53$. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

For $m\le272$, each possible kernel has $n\le264$.

Run the finite table comparison with `--kernel-table` pointing to
the table produced with the depth recurrence. For the small
exponents, pass `44` to the compiled
[rank generator](nonsolvable_cofactor_twenty_one_ranks.cpp) and pipe
its output to the Python computation with `--ranks`.
