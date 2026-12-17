# Relative growth for groups with odd part three and a normal Sylow subgroup

Write $P_1=P$ and $P_{i+1}=P_i^2[P_i,P]$ for a finite 2-group $P$.
Let $V=P/P_2$, $d=\dim V$, and $w=\log_2|P_2|$. Let
$w_0=\dim(P_2/P_3)$ and let $s$ be the dimension of the image of the
commutator map from $\Lambda^2 V$ to $P_2/P_3$.
Consider the groups of order $3\cdot2^a\le2^m$ with a normal Sylow
subgroup whose Sylow 2-subgroup $P$ satisfies $d\ge45$ and $w\le 3d/5$.
Their total number is less than $g(2^m)/4$.

## From a central extension to a relative count

Let $S$ be the image of inflation
$H^2(V,\mathbb F_2)\to H^2(P,\mathbb F_2)$. The five-term sequence for
$P_2\lhd P$ shows that the inflation kernel has dimension $w_0$.
Indeed, inflation on degree one is an isomorphism and the invariant
homomorphisms $P_2\to\mathbb F_2$ are exactly those that factor through
$P_2/(P_2^2[P_2,P])$. Hence
$$
\dim S=\binom{d+1}{2}-w_0.
$$
Write $A$ for the image of $\operatorname{Aut}(P)$ in $\mathrm{GL}(V)$.
Its action determines the action on $S$ by naturality.

An independent pair in $S$ defines a central extension $E$ of $P$
by $B=C_2^2$. Its transgression $H^1(B,\mathbb F_2)\to
H^2(P,\mathbb F_2)$ is injective, so $B\le\Phi(E)$ and $E$ has rank $d$.
Changes of basis in $B$ identify independent pairs spanning the
same plane. An isomorphism of pointed groups $(E,B)$ induces an
automorphism of $P$. This gives at least
$$
\frac{\genfrac{[}{]}{0pt}{}{\dim S}{2}_2}{|A|}
$$
isomorphism classes of pointed groups. For each resulting group
$E$, its elementary abelian group $(Z(E)\cap\Phi(E))[2]$ maps into
$(Z(P)\cap P_2)[2]$ with kernel contained in $B$. In particular,
if $z(P)=\dim(Z(P)\cap P_2)[2]$, the number of possible marked
subgroups of $E$ is at most
$\genfrac{[}{]}{0pt}{}{z(P)+2}{2}_2$.
Give each pointed type from $P$ the reciprocal of this upper bound
as its weight. The sum of weights for any fixed target $E$ is at
most one, since each weight is at most the reciprocal of the actual
number of candidate subgroups of $E$. The Gaussian bounds thus give
a contribution from each source type $P$ of at least
$$
2^{d^2+d-2w_0-2z(P)-6-\log_2|A|}.
$$

## Stabilizers on the Frattini quotient

The commutator map gives an $A$-invariant $s$-dimensional space
of alternating forms on $V$. If it contains a form of rank $2r\ge4$,
the orbit of that form has size at most $2^s$. Its stabilizer in
$\mathrm{GL}(d,2)$ has order
$$
|\mathrm{GL}(d-2r,2)|\,|\mathrm{Sp}(2r,2)|\,2^{2r(d-2r)}.
$$
The exponent in this bound is at most $d^2-2rd+2r^2+r$.
For $2\le r\le d/2$ the loss from $d^2$ is at least $4d-10$.
Since $s,w_0,z(P)\le w$, the weighted contribution from $P$ is
at least $2^{5d-5w-16}\ge2^{2d-16}$.

Suppose every nonzero form has rank two and $s\ge2$. Express each form
as the wedge of two independent linear forms. The two-dimensional
support spaces of any two distinct forms intersect in a line, since
otherwise their sum has rank four. Choose two of the supports with
intersection a line $L$ and sum a three-dimensional space $H$.
Any other support which does not contain $L$ lies inside $H$, since
it intersects each of the first two supports in a line distinct
from $L$. If such a support occurs, a support containing $L$ must
also lie in $H$, since otherwise it could not intersect the support
inside $H$ that misses $L$. If no such support occurs, all forms
have the same wedge factor and joint support of dimension $s+1$.
Thus the invariant joint support has dimension $j$ between three
and $w+1\le d-3$. The stabilizer loses at least $j(d-j)\ge3d-9$
in its exponent relative to $d^2$. The weighted contribution
is at least $2^{4d-4w-15}\ge2^{8d/5-15}$.

Finally suppose $s\le1$ and there is no form of rank at least four.
The square map from $V$ to $P_2/P_3$ modulo the image of the
commutator map is linear and surjective. Its kernel is invariant
and has codimension $k=w_0-s$. If $k\ge3$, again the stabilizer
loses at least $3d-9$, since $k\le w\le d-3$. If $s=1$ and $k\le2$,
the unique nonzero alternating form gives stabilizer loss at least
$2d-3$ and $w_0\le3$. This gives contribution at least
$2^{3d-2w-15}\ge2^{9d/5-15}$. If $s=0$ and $k=2$, preserving the
square kernel loses $2d-4$, so the contribution is at least
$2^{3d-2w-14}\ge2^{9d/5-14}$.

If $s=0$ and $w_0=1$, the square map yields an $x\in P$ with
$P_2=\langle x^2\rangle P_3$. The assumption $s=0$ gives
$[x,P]\le P_3$. The square commutator identity inductively gives
$[x^{2^j},P]\le P_{j+3}$, since squaring and commutation send
$P_{j+3}$ into $P_{j+4}$. If
$P_i=\langle x^{2^{i-1}}\rangle P_{i+1}$, the second factor is
central of exponent two modulo $P_{i+2}$. Thus the only generator
needed for the squares of $P_i$ modulo $P_{i+2}$ is $x^{2^i}$.
Also $[P_i,P]\le P_{i+2}$ by the preceding commutator bound.
This proves $P_{i+1}=\langle x^{2^i}\rangle P_{i+2}$. Descend
from the termination of the series to obtain $P_2=\langle x^2\rangle$.
Hence $z(P)\le1$, and preserving the square kernel loses $d-1$.
The weighted contribution is at least $2^{2d-11}$.

If $w_0=0$, then $P_2=P_3$. The series terminates, so $P_2=1$.

## Normal Sylow actions

For each rank-$d$ Sylow 2-subgroup $P$, the number of groups of
order $3|P|$ with a normal Sylow subgroup is at most
$2^d+|\mathrm{GL}(d,2)|_3$. The normal 3-subgroup admits at most
$2^d$ actions of $P$. With normal $P$, every action of $C_3$ has
a representative in a fixed Sylow 3-subgroup of
$\operatorname{Aut}(P)$, and the kernel of the Frattini action is
a 2-group. The 3-adic valuation of $|\mathrm{GL}(d,2)|$ is at most
$3d/4$, by summing $1+\nu_3(i)$ over $1\le i\le\lfloor d/2\rfloor$.
The normal Sylow weight is therefore less than $2^{6d/5+1}$.

When $P=C_2^d$, the action on a normal $C_3$ has at most two types,
since the general linear group is transitive on the nonzero linear
functionals. The actions on normal $P$ have at most
$\lfloor d/2\rfloor+1$ types by the dimensions of the trivial and
two-dimensional irreducible summands. Thus the total normal Sylow
weight is at most $\lfloor d/2\rfloor+3$. The extension argument
with $w_0=z(P)=0$ and $|A|\le2^{d^2}$ gives contribution at least
$2^{d-6}$, which is above four times this weight at $d\ge45$.

For every other $P$, the lower bounds on the weighted contribution
are at least $2^{6d/5+3}$ at $d\ge45$, more than four times its
normal Sylow weight. All target groups $E$ have order $2^{a+2}$.
Adding the weights proves the comparison.


## Summing the different orders

Fix $m$ and $w$, and set $d_0=\max(45,\lceil5w/3\rceil)$.
For each $d\ge d_0$ with $3\cdot2^{d+w}\le2^m$, multiply the
target groups $E$ by $C_2^{m-d-w-2}$. The exponent is nonnegative,
since $3>2$. For fixed $d,w$, direct product cancellation shows that
this preserves distinct target isomorphism types. The rank of
the resulting group of order $2^m$ is $m-w-2$. Different $w$
therefore contribute to disjoint sets of target ranks.

At each $d$ the non-elementary normal Sylow action weight is at most
$2^{6d/5}(1+2^{-d/5})<2^{6d/5+1/4}$, since $d\ge45$.
When $w\ge1$ and $(s,w_0)\ne(0,1)$, the contribution exponents
proved above are all at least
$\min(4d-4w-15,3d-2w-15)$. This minimum is at least
$8d_0/5-15$ at $d=d_0$, and increases by at least three each time
$d$ increases by one. If $N_w$ counts the target groups of rank
$m-w-2$ and order $2^m$, the sum of those normal Sylow counts over
$d\ge d_0$ is thus at most
$$
N_w\,2^{-11/4}\sum_{j\ge0}2^{-9j/5}<\frac9{40}N_w .
$$
The last inequality uses $2^{-11/4}<3/20$ and $2^{-9/5}<1/3$.

For $(s,w_0)=(0,1)$ the weighted contribution exponent is at least
$2d-11$. Its sum costs less than
$N_w\,2^{-24}\sum_{j\ge0}2^{-4j/5}<N_w/40$,
using $d_0\ge45$ and $2^{-4/5}<2/3$.
For $w=0$ the Sylow 2-subgroups are elementary abelian.
Their total weight relative to $N_0$ is at most
$\sum_{d\ge45}d\,2^{6-d}=46\cdot2^{-38}<1/4$.
Summing the disjoint target ranks proves the cumulative claim.
