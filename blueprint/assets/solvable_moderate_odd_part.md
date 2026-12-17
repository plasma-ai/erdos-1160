# Solvable groups of high Sylow rank with a moderate odd part

Write $g(n)$ for the number of group isomorphism classes of order $n$.
For a solvable group of order $2^ah$ with $h$ odd, let $d$ be the
Frattini rank of its Sylow 2-subgroup. For every $m\ge370$, the total
number of solvable groups of order at most $2^m$ with $h>2^{148}$ is
less than $g(2^m)/8$. For every $m$, the total count over the union of
the following ranges is less than $g(2^m)/16$. In each row $d\ge200$
and $h\le2^{a/6}$.

| Maximum $a/d$ | Lower bound on $h$ |
| ---: | ---: |
| $2$ | $h>1024$ |
| $8/5$ | $h>128$ |
| $3/2$ | $h>64$ |

Either Sylow position is allowed.

## Counting groups above one Sylow 2-subgroup

Fix a Sylow 2-group $S$ of order $2^a$ and rank $d$, and an odd part
$h$. For each group $G$ to be counted write $P=O_2(G)$ and $Q=G/P$.
Put $|Q|=2^jh$ and $B=\log_2 h$. Then $O_2(Q)=1$. The Fitting subgroup
$F$ of $Q$ is odd, and $Q/F$ embeds in $\operatorname{Out}(F)$ by the
self-centralizing property of the Fitting subgroup. Hence
$$
j\le \tfrac85 B.
$$
To verify the numerical bound, a Sylow 2-subgroup of
$\operatorname{Aut}(F)$ preserves each Sylow subgroup of the nilpotent
group $F$. Its order is at most the product of $|\operatorname{GL}(r,p)|_2$
over the odd-prime Sylow ranks $r$ of $F$, since the kernels of their
Frattini actions are $p$-groups. For $u=\lfloor r/2\rfloor$, the
2-adic valuation of $|\operatorname{GL}(r,p)|$ is
$r v_2(p-1)+u v_2(p+1)+v_2(u!)$. At $p=3$ this is at most
$5r/2<(8/5)r\log_2 3$. For $p\equiv1\pmod4$ it is at most
$r(\log_2p+1)\le(8/5)r\log_2p$. For $p\equiv3\pmod4$, $p\ge7$,
it is at most $r(2+\log_2(p)/2)\le(8/5)r\log_2p$. Sum over the Sylow
subgroups and use $|F|\le h$.

Fix $Q$ and in it fix an odd Hall subgroup $H$ and a Sylow 2-subgroup
$T$. The product $HT$ is all of $Q$ by its order. Also $F\le H$ because
$F$ is a normal odd subgroup. In counting extensions we can identify
the fixed $S$ with the preimage of $T$ in $G$. The projection $S\to T$
has at most $2^{jd}$ choices, one image for each generator. Its kernel
is $P$.

The preimage of $H$ splits over $P$. Choose a complement $H'$ and
let $\rho\colon H\to\operatorname{Aut}(P)$ denote its action.
Write $F'$ for the lift of $F$ inside $H'$ and set $L=N_G(F')$.
Since $F'$ is a complement to $P$ in the normal preimage of $F$,
conjugacy of such complements gives $G=PL$ and $L$ maps onto $Q$.
The kernel of this map is $C=C_P(F')$, determined by $\rho$. Indeed
an element of $P$ normalizing $F'$ acts trivially on it because
$F'$ maps injectively into $Q$. The group $H'$ lies in $L$.

Let $d_0$ be the Frattini rank of $P$. The number of choices of $\rho$
is at most $2^{(a-j+B)d_0}\le2^{(a-j+B)(a-j)}$. In fact there are at
most $|H|^{d_0}$ equivalence classes of $d_0$-dimensional representations
of the odd group $H$ over $\mathbb F_2$, by complete reducibility.
There are at most $|H|$ simple modules, since each occurs in the regular
module. Encode the simple summands by a sorted list padded with trivial
modules to length $d_0$, stopping when their dimensions sum to $d_0$.
Each linear equivalence class has at most $2^{d_0^2}$ actual maps into
$\operatorname{GL}(d_0,2)$. The kernel of the Frattini action of
$\operatorname{Aut}(P)$ is a 2-group of order at most
$|\Phi(P)|^{d_0}$, by the images of generators. Any two lifts of the same
linear map are conjugate by this kernel. For this, first restrict to the
linear image of $H$: a map from an odd group to the kernel is trivial,
and the image of the lift is a complement in the preimage of the linear
image. Schur–Zassenhaus conjugacy then applies. Thus at most
$2^{(a-j-d_0)d_0}$ actual lifts contribute per linear map.

Choose lifts in $S\cap L$ of a fixed generating set of $T$ of size at
most $j$. Each lift has at most $|P|$ choices inside $S$. These lifts and
$C$ determine $S\cap L$, since they generate a subgroup projecting onto
$T$ and $C$ is the kernel of $L\to Q$. These choices specify an
extension of $C$ by $T$. They also specify, jointly with $\rho$, the
outer action of all of $Q$ on $C$: use the conjugation by those lifts
on the generators of $T$ and the restriction of $\rho$ to $C$ on the
generators of $H$.

For two extensions inducing that outer action, choose sections with
the same automorphism representatives on $C$. The quotient of their
factor sets is a $Z(C)$-valued 2-cocycle, since the factor sets induce
the same inner corrections to multiplication of the representatives.
The class of the difference vanishes precisely for equivalent
extensions. Restriction to $T$ is injective on $H^2(Q,Z(C))$, because
corestriction after restriction is multiplication by the odd index
$h$ on a finite 2-group. The fixed extension over $T$ therefore
leaves at most one equivalence class for $L$ as an extension of $C$
by $Q$. Use a representative of that extension class. There are at most
$|C|^{j+\lfloor B\rfloor}$ possible placements in it of the marked
generator lifts from $S\cap L$ and $H'$. Each lies over its prescribed
generator of $Q$. The action $L\to\operatorname{Aut}(P)$ is then
determined, since $L$ is generated by these lifts and $C$, and their
actions on $P$ are specified. The group $G$ is recovered as the quotient
of $P\rtimes L$ identifying the two copies of $C$.
[Restriction and corestriction, Brown, §3](https://pi.math.cornell.edu/~kbrown/papers/cohomology_hangzhou.pdf)

Multiplying these bounds shows that for fixed $Q$ the count above
$S$ has logarithm at most
$$
jd+(a-j)(a+j+2B)
\le a^2+2aB+\tfrac85Bd.
$$
The [solvable group bound](solvable_large_odd_part.md)
with even exponent $j$ and odd part $h$ gives
$$
\log_2 S(2^jh)\le 3B^3/5+4B^2+12B.
$$
Indeed $j\le8B/5$ and $84/53>3/2$. The cubic coefficient in that bound
is at most $(8/5)^3/8+1/18<3/5$, the quadratic coefficient at most
$(8/5)^2/2+8/5+1/3<4$, and the linear coefficient at most
$(9/2)(13/5)<12$. The number of possible $j$ is at most $2^{2B}$
for $B\ge1$. Thus the complete count above $S$, at this fixed odd
part $h$, is bounded by
$$
2^{a^2+2aB+(8/5)Bd+(3/5)B^3+4B^2+14B}.
\tag{1}
$$

## Comparison with the available 2-groups

Put $b=\lceil B\rceil$, $w=a-d$, and $D=\binom{d+1}{2}$. The
[central extension comparison](frattini_extension_comparison.md)
gives each source $S$ a weighted count at least
$2^{b(D-2w-b)-d^2}$ of groups of order $2^{a+b}$ whenever $D\ge2w+b$.
Its total weight is at most $g(2^{a+b})$ at any fixed $a,d,b$.
If $2^a h\le2^m$, then $a+b\le m$, so direct product with
$C_2^{m-a-b}$ preserves the bound on the total weight at $g(2^m)$.

First suppose $d\ge200$, $a\le2d$ and $2^{10}<h\le2^{a/6}$. Here
$w\le d$, $B\le d/3$, and $b\le d/3+1$, so $D\ge2w+b$.

Subtract the exponent in (1) from the source weight exponent.
Using $w\le d$, $a\le2d$, $B\le d/3$, and $b\ge14$, the difference
is at least
$$
b\left[\left(\frac{13}{30}-\frac5{14}\right)d^2
-\frac{263}{30}d-15\right]\ge 4bd.
$$
For the first inequality use $(3/5)B^3\le bd^2/15$,
$4B^2\le4bd/3$, and $b^2\le b(d/3+1)$. For the second, divide by $d$:
the quadratic bound divided by $d$ is increasing and the inequality
holds at $d=200$ by rational substitution.

For $11\le b\le13$, use $B\le b$ instead. The difference divided by
$b$ is at least
$$
\left(\tfrac12-\tfrac5b\right)d^2-\tfrac{71}{10}d-5b-14-\tfrac35b^2.
$$
This exceeds $d$ at $d=200$ for each of the three $b$, and the
difference from $d$ increases with $d$ in each case.

To check the other two rows, put $r=a/d$ and $c=B/d$. The exponent
difference divided by $b$ is at least
$$
\left(\tfrac12-\frac{1+r^2}{b}-\tfrac35 c^2\right)d^2
-(4r-\tfrac9{10}+5c)d-15.
$$
Use $c\le r/6$. With $r\le 8/5$ and $b\ge9$, this is at least
$(139/2250)d^2-(41/6)d-15$. With $r\le3/2$ and $b\ge8$,
it is at least $(9/160)d^2-(127/20)d-15$. In both cases the
bound exceeds $d$ for $d\ge200$. For the boundary values
$b=8$ at $r\le8/5$ and $b=7$ at $r\le3/2$, using $B\le b$ gives
$$
\left(\tfrac12-\frac{1+r^2}{b}\right)d^2
-(4r-\tfrac9{10})d-5b-14-\tfrac35b^2.
$$
This is increasing as $r$ decreases. At the largest $r$ in each
row it exceeds $d$ at $d=200$ and its difference from $d$
increases with $d$.

For each $d$, there are at most $d+1$ values of $a$ between $d$ and
$2d$. For each $b$ there are at most $2^b$ odd parts $h$. Every
source in the union has $b\ge7$ and relative cost at most $2^{-bd}$.
The aggregate relative contribution is bounded by
$$
\sum_{d\ge200}(d+1)\sum_{b\ge7}2^{-(d-1)b}<1/16.
$$
The inner series is less than $2^{1-7(d-1)}$. The first term of the
outer upper bound is at most $201\cdot 2^{1-7\cdot199}$ and successive
terms have ratio below $1/2$.

## All Sylow ranks at sufficiently large odd parts

Write $X=a+B$. The [bound for fixed Sylow ranks](solvable_large_odd_part.md)
bounds the count, after summing over the admissible rank profiles
at a fixed order, by
$$
2^{\max_d\{F(a,d)+ B^3/18\}+X^2/2+9X/2},
\qquad F(a,d)=ad(a-d)/2.
$$
Here the maximum is over the admissible 2-group ranks. Use
$\log_2 p>3/2$ for odd $p$ in the odd cubic terms. The quadratic
terms are at most $X^2/2$ and the exponent includes the number of
rank profiles, at most $2^X$.

For ranks $d\le a/6$, one has $F(a,d)\le5a^3/72$, so
$F(a,d)+B^3/18\le X^3/14$. The same conclusion holds for $d\le2B$.
If $a>0$ and $u=B/a\le1/4$, then $F(a,d)\le (u-2u^2)a^3$, since
$d\le 2B\le a/2$. The difference
$$
\frac{(1+u)^3}{14}-(u-2u^2+u^3/18)
=\frac{31u^2-11u+1}{14}
+\left(\frac1{14}-\frac1{18}\right)u^3
$$
is positive by the negative discriminant of the quadratic.
For $u\ge1/4$, put $t=B/X\ge1/5$ and use $F(a,d)\le a^3/8$.
The function $(1-t)^3/8+t^3/18$ is convex on $[1/5,1]$
and below $1/14$ at both endpoints.

For $m\ge370$, the aggregate of these two families is below
$g(2^m)/16$. Indeed, multiply the bound per order by at most $2^m$
and compare with the Higman lower exponent
$J(m)=2m^3/27-4m^2/9+2m/9-2$. The gap using $J(m)-4$ is at least
$$
\frac{m^3}{378}-\frac{17m^2}{18}-\frac{95m}{18}-6.
$$
It is positive at $m=370$, and dividing by $m^2$ gives an increasing
function for $m>0$. [Higman lower exponent](odd_order_comparison.md)

For the remaining ranks, $a<6d$ and $B<d/2$. If $h>2^{148}$ then
$b\ge149$ and $d\ge296$. We have $w\le5d$ and $b\le d/2+1$, which
give $D\ge2w+b$. Subtracting the exponent in (1) from the central
extension exponent now gives at least
$$
b\left[\left(\frac7{20}-\frac{37}{149}\right)d^2
-\frac{128}{5}d-15\right]\ge4bd.
$$
For this estimate use $a^2+d^2\le37d^2$,
$(3/5)B^3\le(3/20)bd^2$, and $4B^2\le2bd$.
The last inequality holds at $d=296$ and remains true after dividing
by $d$ and increasing $d$.

For each $d$ there are at most $5d+1$ values of $a$. Summing over
$a,h$ and $d$ as above gives the remaining aggregate at most
$$
g(2^m)\sum_{d\ge296}(5d+1)\sum_{b\ge149}2^{-(4d-1)b}
<g(2^m)/16.
$$
The inner sum is less than $2^{1-149(4d-1)}$ and the outer upper
bound decreases geometrically with ratio below $1/2$. The sum of the
absolute and relative bounds proves the claim.
