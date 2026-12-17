# All odd parts at least seventeen from comparison exponent 328

For every integer $m\ge328$, the cumulative number of groups of order
at most $2^m$ whose odd part is at least 17 is less than $g(2^m)/4$.
Together with the [nonsolvable odd-part-15 comparison](nonsolvable_cofactor_fifteen.md),
this bounds the cumulative count of **all nonsolvable groups** by
$g(2^m)/2$ for every $m\ge328$. Burnside's theorem and the odd-order
theorem imply that a nonsolvable group has at least two distinct odd
prime divisors in its order.

## Counting linear action types with a fixed Sylow restriction

Let $S$ be a Sylow 2-group of order $2^a$ and rank $d$, $P=O_2(G)$,
and $Q=G/P$. Fix $Q$ and its Sylow 2-subgroup $T$ of order $2^j$.
Write $h$ for the odd part, $B=\log_2 h$ and $b=\lceil B\rceil$.
Let $M(S,Q)$ be the number of groups with this Sylow 2-type and
quotient $Q$. Let $A_S$ be the image of $\operatorname{Aut}(S)$
on $S/\Phi(S)$.

The [fixed-Sylow encoding](all_group_moderate_odd_part.md#a-fixed-sylow-encoding)
starts by specifying a projection $\pi\colon S\to T$ and uses at most
$2^{jd}$ possible projections. For each projection its kernel $P$ is
fixed, with rank $d_0$, Frattini quotient $V$, and induced linear
$T$-action $\tau$. There are at most $(h(d_0+1))^{d_0}$ ambient linear
isomorphism classes of $Q$-actions extending $\tau$. This follows by
splitting off the action as a summand of the induction of its fixed
$T$-restriction. Among two linear actions in the same class that
restrict to exactly $\tau$, every intertwiner centralizes $\tau$.

Put $d_T=d(T)$ and $q=\dim V_T$ for the dimension of the coinvariants. The exact sequence in cohomology for $P\lhd S$ gives $q\le d-d_T+\dim H^2(T,\mathbb F_2)$. A rank-$d_T$ presentation of $T$ needs at most $d_T(2j+1-d_T)/2$ relators. [Relator bound by Frattini rank](odd_order_comparison.md#a-bound-by-frattini-rank-for-prime-powers)

Recording the relator values on central extensions therefore gives $\dim H^2(T,\mathbb F_2)\le d_T(2j+1-d_T)/2$. Subtracting $d_T$, the resulting bound is at most $j(j-1)/2$. Consequently $q\le d+j(j-1)/2$. The group algebra of the 2-group $T$ over $\mathbb F_2$ has nilpotent augmentation ideal, so Nakayama's lemma gives $q$ generators for the $T$-module $V$. A commuting map is determined by their images, and therefore
$$
|C_{\operatorname{GL}(V)}(\tau(T))|\le 2^{d_0q}.
$$
Combined with the lifts of an outer action in the fixed-Sylow encoding,
this gives the following absolute bound on the extension count, where
$c_j=j(j-3)/2$.
$$
\log_2 M(S,Q)\le jd+\frac{(a+d+c_j)^2}{4}
 +a(B+\log_2(a+1)).
\tag{1}
$$
Indeed the centralizer and outer lift exponents together are at most
$d_0(q+a-j-d_0)\le(a+d+c_j)^2/4$. The other exponent, from the ambient
linear classes, is at most $a(B+\log_2(a+1))$.

## Cancelling the Sylow automorphism factor

For the relative count, organize the projections $\pi$ into orbits
under $\operatorname{Aut}(S)$. For one orbit representative let $U$
be its stabilizer, $U_V$ its image in $\operatorname{GL}(V)$, and $A_0$
its image in $A_S$. Changes by $U$ preserve the exact outer $T$-action.
In particular $U_V$ lies inside $C=C_{\operatorname{GL}(V)}(\tau(T))$.
Each ambient class of linear $Q$-actions with the specified restriction
splits into at most $[C:U_V]$ $U_V$-orbits. We may choose one representative
per such orbit, because an element of $U$ inducing a conjugating linear
map also transports the extension marking without altering $\pi$.

The image in $S/\Phi(S)$ of $P$, say $E$, has codimension $d_T$.
The kernel of $U\to U_V$ fixes $E$ pointwise, since $P/\Phi(P)\to E$
is surjective. It also acts trivially on $(S/\Phi(S))/E=T/\Phi(T)$.
Its image on $S/\Phi(S)$ therefore has order at most
$2^{(d-d_T)d_T}$. It follows that $|A_0|\le |U_V|2^{(d-d_T)d_T}$.
For each projection orbit we now have
$$
|A_S|[C:U_V]\le [A_S:A_0]\,|C|\,2^{(d-d_T)d_T}.
$$
The index $[A_S:A_0]$ is at most the length $[\operatorname{Aut}(S):U]$
of that projection orbit. Summing over the projection orbits and
using $(d-d_T)d_T\le jd$ yields
$$
\log_2\bigl(|A_S|M(S,Q)\bigr)\le 2jd+\frac{(a+d+c_j)^2}{4}
+a(B+\log_2(a+1)).
\tag{2}
$$
The fixed-Sylow proof bounds the outer lifts and the final extension
with fixed restriction to $T$, exactly as before applying this orbit
count. No assertion about all modular representations of $Q$ is
needed beyond its induced module from the specified $T$-action.

## The quotient census and small Sylow orders

Use the [simple-order estimate](simple_order_balance.md) to get
$j\le8B/5$. For fixed odd part $h$ with $5\le b\le104$, the quotient
census from the [radical bound](radical_large_odd_part.md), summed over
all possible $j$, gives upper exponent
$$
U(b)=\frac9{16}b^3+9b^2+25b.
$$
Indeed $j+B\le13b/5<512$. In the census the cubic coefficient with
$B$ in place of $b$ is at most $64/125+1/(8\rho^2)<9/16$, where
$\rho=84/53<\log_2 3$. The quadratic coefficient is at most
$(5/6+9/20)(13/5)^2<9$. The linear exponent, including at most
$2^{2B}$ choices of $j$, is below $25b$.

The simpler bound from the fixed-Sylow encoding, without the
centralizer gain, is $a^2+a(b+\log_2(a+1))$ per quotient for every
$S$, since $jd+(a-j)^2\le a^2$. The elementary count of rank-$d$
2-groups is at most $2^{ad(a-d)/2}\le 2^{a^3/8}$. With $a\le264$
and an upper bound $b\le b_*$, summing over ranks, exponents and odd
parts gives upper exponent
$$
E(b_*)=264^3/8+264^2+264(b_*+9)+U(b_*)+b_*+18.
$$
In fact $\log_2(a+1)<9$, and the product of the number of ranks and
exponents is at most $265^2<2^{18}$.

Let $J(m)=2m^3/27-4m^2/9+2m/9-2$, a lower exponent for $g(2^m)$.
For $m\ge351$, $E(104)=3132298<J(351)-5$. For $328\le m\le350$,
first count the groups with $B\ge3m/16$ using the radical bound.
The normalized cubic part is at most
$$
K=\max\left\{\frac{(13/16)^3+(3/16)^3/\rho^2}{8},
\frac{1}{8\rho^2}\right\}
$$
by convexity and the odd-part restriction. The normalized logarithmic
gap from $J(m)-5$ after summing over orders is at least
$$
(2/27-K)m-23/18-(\log_2 m)/20-167/(18m)-7/m^2.
$$
This is positive at $m=328$ even with $\log_2 328$ replaced by 9, and increases thereafter. The remaining small Sylow orders obey $b\le b_* = \lceil3m/16\rceil$. The [exact computation](all_groups_odd_part_at_least_seventeen.py) checks $E(b_*)<J(m)-5$ for all $328\le m\le350$. Thus the small Sylow orders in the retained range contribute less than $g(2^m)/32$. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

## Frattini rank at most $5a/8$ for $a\ge265$

Put $W(a,d)=d^2/2+d(a-d)+13$. For fixed order $2^a$ and ranks $d\le5a/8$, the sum of $2^{W(a,d)}$ over the isomorphism types of $S$ is at most $2^{J(a+3)-a}$ in each of the two nonabelian families. For strictly nonsaturated groups this is the [weighted low-rank estimate](low_rank_strict_nonsaturation.md). For saturated and binary-endpoint groups, multiply the [unweighted bound](low_rank_saturated.md) $2^{2a^3/27-4a^2/9-1}$ by the maximum of $2^W$ on the rank range and compare with $J(a+3)-a$. Abelian groups satisfy the same weighted estimate, since there are at most $2^a$ such types.

To replace the abstract weight $2^W$ by a quotient extension
multiplier, it suffices to show that the excess exponent is at
most $2(b-3)a^2/9$. This is at most $J(a+b)-J(a+3)$, by the
derivative and convexity of $J$ on the interval. For $a\ge265$
we use $\log_2(a+1)\le a/30$, which holds at 265 and increases
in slack thereafter.

For $b\ge8$, use the whole simpler exponent, ignoring the
subtracted $W$. This requires
$$
\frac{2(b-3)}9a^2-\frac{31}{30}a^2-ab-U(b)\ge0.
$$
The left side is concave in $b$ and at both endpoints $8,104$
it is positive at $a=265$. For fixed $b$ its quotient by $a$
increases with $a$.

For $5\le b\le7$ put $j_b=\lfloor8b/5\rfloor$ and $c_b=j_b(j_b-3)/2$. Each $j$ is at most $j_b$ and has $c_j\le c_b$. The leading quadratic term in (1) minus $W$ is $a^2/4-ad/2+3d^2/4\le a^2/4$ for $0\le d\le5a/8$. The comparison now requires
$$
\left(\frac{2(b-3)}9-\frac14-\frac1{30}\right)a^2
-\left(\frac{13c_b}{16}+\frac{5j_b}{8}+b\right)a
-\frac{c_b^2}{4}-U(b)\ge0.
$$
Again substitution at $a=265$ verifies the claim, and division by
$a$ shows the difference increases afterwards.

For fixed $a,h$ these estimates give at most $3\cdot2^{-a}g(2^m)$,
since $a+b\le m$. Summing over $a\ge265$ and at most $2^{104}$ odd
parts gives less than $g(2^m)/32$.

## Greater Frattini ranks for $a\ge265$

Let $d>5a/8$, $r=8/5$, $w=a-d$, and $D=d(d+1)/2$. Then
$d\ge166$, $a\le rd$, and $\log_2(rd+1)\le d/18$. The latter
holds at 166 and increases in slack afterwards. We have
$D\ge2w+b$ since $b\le104$. Use the
[Frattini extension comparison](frattini_extension_comparison.md)
with shift $b$. The source $S$ gives weight at least
$2^{b(D-2w-b)}/|A_S|$ in the target of order $2^{a+b}$, and the
sum of these source weights is at most $g(2^m)$ for fixed $a,d,b$.

For $8\le b\le104$, use the simpler extension exponent, plus
$d^2$ to pay for $|A_S|$. Using $a\le rd$, the gain has lower
bound
$$
\left(\frac b2-1-r^2-\frac r{18}\right)d^2
+b(5/2-3r)d-b^2-U(b).
$$
It is at least $bd$ at $b=8,104$ and $d=166$ by rational
substitution. Keeping either endpoint $b$ fixed, the difference
from $bd$, divided by $d$, increases with $d$. The bound minus
$bd$ is concave in $b$, proving the comparison throughout.

For $5\le b\le7$, use (2), which has already paid for $|A_S|$.
The corresponding gain is at least
$$
\left(\frac b2-\frac{(r+1)^2}{4}-\frac r{18}\right)d^2
+\left[b(5/2-3r)-2j_b-\frac{(r+1)c_b}{2}\right]d
-b^2-\frac{c_b^2}{4}-U(b).
$$
At $d=166$ all three cases exceed $bd$, and the inequalities
remain true by dividing by $d$ and increasing $d$.

There are at most $d+1$ possible $a$ per $d$ and at most $2^b$ odd
parts per $b$. The aggregate ratio to $g(2^m)$ is at most
$$
\sum_{d\ge166}(d+1)\sum_{b\ge5}2^{-b(d-1)}<1/32.
$$
The computation checks the initial term and geometric ratios.

## Adding the counts

For $m\ge532$ apply the [large fixed odd-part cutoff](all_group_moderate_odd_part.md)
to $h>2^{104}$, at a cost below $g(2^m)/8$. For $351\le m\le531$,
such groups already satisfy $B>3m/16$ and are bounded by the
absolute estimate above, at a cost below $g(2^m)/32$. For
$328\le m\le350$, we made the same absolute estimate for every
$B\ge3m/16$ before using the small Sylow order bound. The low and
high rank counts and the small Sylow order count each cost less
than $g(2^m)/32$. Their sum, including the large odd parts,
is less than $g(2^m)/4$ in all ranges.
