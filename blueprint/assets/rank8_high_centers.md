# Rank eight at order 262144 with Frattini center of order 128 or 256

Let $P$ have order $2^{18}$ and Frattini rank eight, and write
$E=\Phi(P)$, $Z=Z(E)$ and $Q=E/Z$. Here $|E|=1024$ and we count
the cases $|Z|=128,256$. The [integer computation](rank8_high_centers.py)
gives the combined bound
$$
658400412467184427350849909096675119631473000155438622732418975837764126147880683352729720996760427006639502922874880
<2^{389}.
$$
Its product with the normal Sylow action factor 499 is below $2^{398}$.

## Center-fixing outer automorphisms

Write $e=d(Z)$. An automorphism fixing $Z$ pointwise induces an
automorphism of $Q$. The kernel of that induced action embeds in
$\operatorname{Hom}(Q,Z)$ by the central changes on cosets. The
inner automorphism group has order $|Q|$ and fixes $Z$ pointwise.

For $|Q|=4$ we have $Q=C_2^2$, since a cyclic central quotient
makes a group abelian. Thus the center-fixing outer Sylow order
is at most $2^{2e-1}$, using the $2$-part of $|\mathrm{GL}(2,2)|$
and dividing by the order four of the inner group.

For $|Q|=8$ the possibilities are $C_2^3$, $D_8$, and $Q_8$.
To exclude $C_4\times C_2$, take lifts $x,y$ of its standard
generators. Then $y^2$ is central and $[x,y]$ is central of order
at most two. Consequently $x^2$ commutes with both lifts and with
$Z$, contradicting $x^2Z\ne Z$. Here $D_8$ and $Q_8$ each have
abelianization $C_2^2$ and automorphism Sylow two order eight.
Dividing by the inner group leaves a center-fixing outer Sylow
order at most $2^{2e}$.

For $Q=C_2^3$, its commutator map is $\beta:\bigwedge^2 Q\to Z[2]$.
Its rank is at least two, because an alternating scalar form on a
space of dimension three has a nonzero radical, whereas a vector
in the common radical of $\beta$ lifts to a central element.
Every induced automorphism on $Q$ preserves $\beta$. The exterior
square of $\mathrm{GL}(3,2)$ is its full three-dimensional dual
action. Thus the group preserving $\beta$ has order at most four.
If $\ker\beta$ is one-dimensional, the action must fix that line
and act identically modulo it, with just two possible shear
entries. A zero kernel forces the identity. The center-fixing
outer Sylow order is therefore at most $2^{3e-1}$.

## Counting kernels and lifting actions

Fix the abelian center type. If $Q=C_2^q$ with $q=2$ or $3$, the
kernel type is determined by $t=q(q+1)/2$ square and commutator
parameters. The squares lie in $Z/2Z$ and the commutators in
$Z[2]$. Lifts can be chosen to fix square representatives.
The relations on the lifts and on the center then determine
all products in normal form. For each cyclic exponent of $Z$
of multiplicity $m$, invertible matrices over those cyclic
factors act by the same $\mathrm{GL}(m,2)$ on both kinds of
parameters. This gives at most
$\sum_{r\le\min(m,t)}{t\brack r}_2$ orbits, according to the
kernel of the parameter map from $\mathbb F_2^t$ to
$\mathbb F_2^m$. Take the product over the exponent multiplicities.
For nonabelian $Q$ use all 49,487,367,289 types of order 1024 as a
bound for the number of choices of $E$.
[Horn's group-count table](https://groups.quendi.de/)

Up to change of basis of $P/E=C_2^8$, an outer action is specified
by its elementary abelian image, which can be conjugated into a
fixed Sylow two subgroup. Its projection to $\operatorname{Aut}(Z)$
lies in a fixed Sylow two subgroup there. If the pointwise kernel
on $Z$ in the outer Sylow has order at most $2^u$, an image of rank
$s$ on $Z$ lifts to at most
$$
L_u(s)=\sum_{0\le r\le\min(u,8-s)}{u\brack r}_2 2^{(u-r)s}
$$
outer action images. The sum chooses a rank-$r$ kernel and a
coset for each basis element of the fixed rank-$s$ projected image.
The number of rank-$s$ images contained in $I$ candidate elements
is at most $\prod_{i<s}(I-2^i)/|\mathrm{GL}(s,2)|$ if $2^s\le I$,
rounded down, and is zero otherwise. Both subgroup bounds count
ordered bases. If all nonidentity differences from the identity
have image of order two, use the sharper rank-$s$ bound
$2(2^e-1){e\brack s}_2$, with $e-1$ instead of $e$ for an elementary
center. Such differences have a common image or a common functional,
as in the [previous outer action proof](rank_seven_65536.md).

## Extension counts

Write $a=\log_2|(1-\tau)Z|$ and $b=\log_2|(1+\tau)Z|$ for an
element $\tau$ of a projected action. For $|Z|=2^\ell$, splitting
off the cyclic subgroup for $\tau$ in $C_2^8$ gives the exponent
bound
$$
\log_2|H^2(C_2^8,Z)|\le 28(\ell-a)+8\min(e,\ell-a-b).
$$
The factor $28$ applies to the fixed subgroup and the factor $8$
to the positive cyclic cohomology, whose order is $2^{\ell-a-b}$
and whose rank is at most $e$. A trivial or negation-generated
action has exponent at most $36e$ by the same cohomology estimates.
For a fixed outer action the number of extensions is at most this
cohomology cardinality. [Cohomology bound](corank_four_bounds.md)

For $\ell=8$ use $b\ge\max(0,a-(8-e))$. Indeed $(1-\tau)Z$
lies in $(1+\tau)Z+2Z$. Classify the images as trivial, with
largest difference logarithm one, with largest difference
logarithm two, or with some difference logarithm at least three.
In the nontrivial cases insert respectively $a=1,2,3$ in the
nonincreasing exponent bound. For the rank-one case use the sharper
subgroup count above. At largest difference two, use only Sylow
involutions with difference image of order at most four. For the
last case use all Sylow involutions. The counts for all order-256
center types are in the
[order-32768 calculation](rank_seven_32768.md).

For $\ell=7$ and elementary center, the difference and norm agree.
Split the actions into the same four cases with $a=b$, counting
candidate projected images by the corresponding identity, rank-one,
restricted or full Sylow sets. In the range $a\le2$ the Sylow contains
9,208 such candidate involutions, by the upper unitriangular rank
recurrence from the order-32768 calculation.

For a nonelementary center of order 128, count the trivial and
negation-generated actions separately. If some element has $a,b\ge2$,
use fixed logarithm at most five and cyclic logarithm at most three,
with the full Sylow involutions. If some $a\ge2$ but no element has
both images of order at least four, all elements are within
difference image of order at most two from identity or negation.
Their number is at most $2(1+(2^e-1)^2)$. Use fixed and cyclic
logarithms at most five. Finally, if all differences have image
of order at most two and some element differs from both identity
and negation, it has $a=1,b\ge1$. Use fixed logarithm at most six,
cyclic logarithm at most $\min(e,5)$, and the rank-one action count.
The full Sylow involution counts for each center type come from
the [order-16384 proof](rank_seven_16384.md).

The computation multiplies the extension bounds by the lift counts for
each action case, adds over the center types and includes the
bound for nonabelian central quotients of order eight.
