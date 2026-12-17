# A fixed odd-part cutoff for all finite groups

For $m\ge532$, the cumulative number of groups of order at most $2^m$
with odd part above $2^{104}$ is less than $g(2^m)/8$. For the nonsolvable
families the odd-part threshold can be lowered to $2^{103}$, with the
same cumulative count bound. Both estimates apply at any Sylow rank.

## A fixed-Sylow encoding

Let $S$ be a fixed Sylow 2-subgroup of order $2^a$ and Frattini rank $d$,
and let $h>1$ be the odd part of the order. Write $B=\log_2 h$. For each
group to be counted let $P=O_2(G)$ and $Q=G/P$, so that $|Q|=2^j h$.
By [the simple-order estimate](simple_order_balance.md),
$$
0\le j\le 8B/5.
$$
For nonsolvable $G$, the same estimate gives $j\le8B/5-3/2$, since a
nonabelian simple section has odd part at least 15 and
$(2/5)\log_2 15>3/2$. The quotient $Q$ is nonsolvable whenever $G$ is,
since $P$ is a 2-group.

Fix $Q$ and a Sylow 2-subgroup $T$ of $Q$. The projection $S\to T$
can be specified by at most $2^{jd}$ choices of generator images.
This fixes the subgroup $P$ of $S$ and the exact outer action of $T$
on $P$. Write $d_0$ for the rank of $P$ and $V=P/\Phi(P)$. Let $A$
denote the image of $\operatorname{Aut}(P)$ in $\operatorname{GL}(V)$.

A linear action of $Q$ on $V$ that extends the specified action of $T$
turns $V$ into a direct summand of the induction of its $T$-restriction.
The counit of induction has an equivariant section by averaging over
cosets, since the index $h$ is odd. The induced module is fixed and has
dimension $hd_0$. By uniqueness of indecomposable decompositions, every
isomorphism type of a $d_0$-dimensional summand can be specified by a
sorted list of at most $d_0$ constituent types. Pad with a dummy type
if necessary. There are at most $(hd_0+1)^{d_0}$ choices, and each
linear isomorphism type gives at most $2^{d_0^2}$ actual linear maps.
This bounds the number of homomorphisms to $A$ with the fixed
restriction as well.

Let $N$ be the kernel of $\operatorname{Out}(P)\to A$. This is a
2-group of order at most $2^{d_0(a-j-d_0)}$, since the corresponding
automorphisms of $P$ are specified by images of a minimal generating
set within fixed Frattini cosets. Lift each linear map to an outer
action along the characteristic lower exponent-two central series
of $N$, imposing the given exact restriction to $T$ at every stage.
At a stage whose kernel is the abelian layer $M$, fix one lift if
possible. Every other lift differs by an $M$-valued 1-cocycle whose
restriction to $T$ is zero. Restriction in degree one is injective
on these cohomology classes since corestriction after restriction
multiplies by the odd index $h$. Thus the cocycle is a coboundary,
and there are at most $|M|$ possibilities. The successive bounds
multiply to $|N|$.

For a fixed outer action, the possible equivalence classes of
extensions form a torsor under $H^2(Q,Z(P))$ when they exist. The
restriction to $T$ is fixed as the extension specified by $S\to T$.
Restriction in degree two is injective by the same odd-index
argument, so this leaves at most one extension class. Equivalently,
choose sections with matching automorphism representatives on $P$
and take the quotient of the two factor systems. It is a central
2-cocycle that is a coboundary on $T$, hence on $Q$.
[Brown, Lectures on the Cohomology of Groups, §3](https://pi.math.cornell.edu/~kbrown/papers/cohomology_hangzhou.pdf)

Multiplying, and then using $d_0\le a-j$, the logarithm of the count
above the fixed $S,Q$ is at most
$$
jd+(a-j+B+\log_2(d_0+1))d_0
\le jd+(a-j)^2+(a-j)B+a\log_2(a+1).
\tag{1}
$$

## The absolute comparison

Set $F(a,d)=ad(a-d)/2$, $X=a+B$, and $\theta=353/5000$. The
[fixed-rank radical bound](radical_large_odd_part.md) and its
radical-free quotient census, summed over admissible rank profiles,
give an upper exponent at each order of
$$
\max_d F(a,d)+\frac{B^3}{18}
 +\left(\frac56+\frac{\log_2 X}{20}\right)X^2+\frac{17X}{2}.
\tag{2}
$$
The maximum ranges only over the ranks being counted. Here the odd
cubic coefficient uses $\log_2 3>3/2$. The same census applies to real
$X\ge1$ because the lists of socle factors and quotient generators
have integer lengths bounded by the displayed real quantities.

If $d\le17a/100$, the cubic term is at most $\theta X^3$, since
$(17/100)(83/100)/2<\theta$ and $1/18<\theta$. If $d\le2B$ and
$u=B/a\le1/4$, it is also at most $\theta X^3$. Indeed,
$F(a,d)\le(u-2u^2)a^3$ and
$$
\theta(1+u)^3-(u-2u^2+u^3/18)
=(\theta-1/18)u^3+(3\theta+2)u^2+(3\theta-1)u+\theta>0.
$$
The quadratic has negative discriminant $1-14\theta-3\theta^2$.
For $u\ge1/4$, or $a=0$, put $t=B/X\ge1/5$. The convex upper bound
$(1-t)^3/8+t^3/18$ is below $\theta$ at both endpoints of $[1/5,1]$.

Allow at most $2^m$ orders and compare with the Higman exponent
$J(m)-4$, for $J(m)=2m^3/27-4m^2/9+2m/9-2$. Dividing the gap by
$m^2$ gives at least
$$
(2/27-\theta)m-\frac{23}{18}-\frac{\log_2 m}{20}
-\frac{167}{18m}-\frac6{m^2}.
$$
At $m=532$ use $\log_2 532<10$ to get a positive rational lower bound. The function increases for $m\ge532$, since the derivative of its logarithmic term is less than $1/(10m)$ in magnitude. Hence these ranks contribute less than $g(2^m)/16$. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

## The relative comparison

Now $d>17a/100$ and $d>2B$. Put $r=100/17$, $b=\lceil B\rceil$,
$w=a-d$, and $D=d(d+1)/2$. For the general count take $b_0=105$.
For the nonsolvable count take $b_0=104$. In both cases $h>2^{b_0-1}$,
$b\ge b_0$, $d\ge2b_0-1\ge207$, $a\le rd$, and $b\le d/2+1$.
The [Frattini extension comparison](frattini_extension_comparison.md)
gives each source $S$ a relative weight at least
$2^{b(D-2w-b)-d^2}$ in order $2^{a+b}$. Its hypothesis $D\ge2w+b$
holds in the stated range. The total source weight for fixed
$(a,d,b)$ is at most $g(2^m)$ by direct product insertion, since
$a+b\le m$.

Let $\rho=84/53$ and $\beta=1/(8\rho^2)$. For fixed $j$ the
quotient census from (2), maximizing the even rank of the quotient,
gives an upper exponent
$$
L(j)=j^3/8+\beta B^3+\left(\frac56+\frac{\log_2(j+B)}{20}\right)(j+B)^2
 +\frac{17}{2}(j+B).
$$
The sharper odd coefficient uses $\rho<\log_2 3$. For fixed $a,d,B$,
the sum of (1) and $L(j)$ is convex on $j\ge0$: its nonlinear terms
are $(a-j)^2$, $j^3$, and a positive multiple of $(j+B)^2\log_2(j+B)$.
It suffices to compare the endpoints $j=0$ and $j=8B/5$, or
$j=8B/5-3/2$ for nonsolvable groups. There are at most $2^{2B}$
choices of $j$ to sum over. In each comparison we may replace $a$
by $rd$, since this increases the fixed-Sylow cost and decreases
the relative weight bound. We use
$$
\log_2(rd+1)\le d/20,\qquad \log_2(13d/10)\le d/25.
$$
At $d=207$ these follow from $(rd+1)^3<2^{31}$ and
$(13d/10)^4<2^{33}$. The differences increase for larger $d$ by
differentiation and $\ln 2>1/2$.

For either endpoint compare the relative weight exponent to the
fixed-Sylow exponent and the total quotient-count exponent. Divide
the difference by $b$. Since $B\le b\le d/2+1$ and $B<d/2$, the
endpoint $j=0$ gives at least
$$
U_0(d)=\left(\frac12-\frac\beta4-\frac{1+r^2+r/20}{b_0}
-\frac1{1000}\right)d^2
-\left(3r-2+\frac5{12}\right)d-\frac{23}{2}.
$$
For example, the quadratic term from $L(0)$ divided by $b$ is at
most $5d/12+d^2/1000$. The contribution from $b^2$ in the weight
is at most $d/2+1$ after the division, cancelling the $d/2$ part
of $D$. The extra quotient sum costs at most two additional bits
per unit $b$.

At $j=8B/5$, the terms $jd+(a-j)^2+(a-j)B$ improve on $a^2+aB$ by
$$
j(2a-d-j+B)\ge \frac85 B(2r-9/5)d+\frac85 B^2
$$
after taking $a=rd$ and using $B<d/2$. As $B/b>1-1/b_0$, put
$\eta=(8/5)(2r-9/5)(1-1/b_0)$. The term $(8/5)B^2$ reduces the
quadratic coefficient $169/30$ from $L(8B/5)$ to $121/30$.
Consequently the gain divided by $b$ is bounded below by
$$
U_1(d)=\left(\frac12-\frac{64/125+\beta}{4}
-\frac{1+r^2+r/20}{b_0}-\frac{169}{25000}\right)d^2
-\left(3r-2+\frac{121}{60}-\eta\right)d-\frac{251}{10}.
$$
Here $\log_2(j+B)\le\log_2(13d/10)\le d/25$. The cubic coefficient
$64/125+\beta$ costs at most $(64/125+\beta)d^2/4$ after division by
$b$. For the nonsolvable endpoint the cubic term $j^3/8$ decreases
by at least $7B^2/5$, since $B>103$. Reducing $j$ by $3/2$ loses
at most $(3/2)(2r-1)d+9/4+(3/2)B$ from the fixed-Sylow gain. Thus
in the nonsolvable case replace $U_1(d)$ by
$$
U_2(d)=U_1(d)+\left(\frac7{10}-\frac{3(2r-1)}{2b_0}\right)d
-\frac32-\frac{9}{4b_0}.
$$
The linear improvement $7d/10$ comes by reducing the nonnegative
quadratic coefficient before applying $B^2/b\le d/2$.

For $b_0=105$, both $U_0(d)$ and $U_1(d)$ are at least $d/16$ for
$d\ge209$. For $b_0=104$, both $U_0(d)$ and $U_2(d)$ are at least
$d/16$ for $d\ge207$. The [exact computation](all_group_moderate_odd_part.py) verifies the
inequalities by rational substitution at the initial $d$. In each case the coefficient on $d^2$
is positive, so $U_i(d)/d$ then increases.

Allow at most $5d+1$ choices of $a$ per $d$ and at most $2^b$ odd
parts per $b$. The relative count divided by $g(2^m)$ is bounded by
$$
\sum_{d\ge207}(5d+1)\sum_{b\ge104}2^{-b(d/16-1)}<1/16.
$$
Here $d/16-1\ge d/32$, and the inner sum is at most
$2\cdot 2^{-104d/32}\le 2\cdot2^{-3d}$. The resulting outer sum is
below $1/16$ by its first term and a successive ratio below $1/4$.
Combining with the absolute comparison gives both claims.
