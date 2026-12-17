# Rank seven with a Frattini kernel of center order 128

Let $P$ have order $2^{17}$ and Frattini rank seven, and put
$E=\Phi(P)$, $Z=Z(E)$ and $Q=E/Z$. Suppose $|Z|=128$, so
$|E|=1024$ and $|Q|=8$. The number of such $P$ is less than
$2^{323}$. The [integer computation](rank7_center128.py) gives
$$
14610332890729953317550451865479844177500249296829541853344001497726344092818751809145920492142592.
$$

## Central quotient and the kernel of restriction

The central quotient $Q$ cannot be cyclic for nonabelian $E$.
If $Q$ were $C_4\times C_2$, lifts $x,y$ of the two generators
would have $y^2\in Z$ and hence $[x,y]^2=1$. It would follow
that $x^2$ commutes with generators of $E$ and belongs to $Z$,
contrary to the order of $xZ$. Thus $Q$ is $C_2^3$, $D_8$ or
$Q_8$, with the latter two denoting the nonabelian groups of
order eight.

Let $e=d(Z)$. The kernel of the action on $Q$ of the automorphisms
of $E$ fixing $Z$ pointwise embeds into $\operatorname{Hom}(Q,Z)$.
An element of this kernel sends $x$ to $xh(xZ)$ with a homomorphism
$h:Q\to Z$. Both $D_8$ and $Q_8$ have abelianization $C_2^2$,
so in those cases there are at most $2^{2e}$ such homomorphisms.
The automorphism groups of $D_8$ and $Q_8$ have orders eight and
24 respectively, so the Sylow two order of the automorphisms
fixing $Z$ pointwise is at most $2^{2e+3}$.

When $Q=C_2^3$, write $B:\bigwedge^2Q\to Z[2]$ for the commutator
map. Its rank is at least two. Otherwise $B$ has zero image or is
a scalar alternating form on a space of odd dimension, and thus
has a nonzero common radical. An element of that radical would
lift to a central element outside $Z$. An automorphism fixing $Z$
pointwise induces $g\in\mathrm{GL}(3,2)$ with
$B\bigwedge^2g=B$. The exterior square identifies the action of
$\mathrm{GL}(3,2)$ with the full linear group on $\bigwedge^2Q$,
since the determinant is one and the exterior square is dual to
the defining representation. The map $\bigwedge^2g$ must induce
the identity on the quotient by $\ker B$. If $\ker B$ is a line,
the subgroup of such maps has order four. In a basis starting
with that line, the sole free entries are the two entries from
the quotient basis to the line. If $\ker B$ is zero, just the
identity is allowed. Since $|\operatorname{Hom}(Q,Z)|=2^{3e}$,
the Sylow two order of the automorphisms fixing $Z$ pointwise
is at most $2^{3e+2}$ in this case.

Passing to outer automorphisms divides each bound by the order
eight of the inner automorphism group, which acts trivially on
the center. Thus the Sylow two order of the kernel of
$\operatorname{Out}(E)\to\operatorname{Aut}(Z)$ is at most $2^u$,
where $u=3e-1$ for $Q=C_2^3$ and $u=2e$ otherwise.

## Counting kernels with elementary central quotient

For $Q=C_2^3$ fix a basis of $Q$. The three squares of its lifts
in $Z/2Z$ and three commutators in $Z[2]$ determine the group
up to the choice of lifts. Changing a lift by $z\in Z$ changes
its square by $2z$ and leaves the commutators fixed. Once these
parameters are chosen, the relations on the lifts and the
specified central group determine all products in normal form.

For each cyclic exponent of $Z$ with multiplicity $m$, the
corresponding $\mathrm{GL}(m,2)$ acts simultaneously on the
square and commutator coordinates for those factors. This
action is realized by lifting invertible binary matrices
to invertible matrices over the appropriate cyclic group.
The orbit of the six vectors under it is determined by the
kernel of their linear map $\mathbb F_2^6\to\mathbb F_2^m$.
Consequently the number of types over this fixed $Z$ is
bounded by the product over cyclic exponent multiplicities
$m$ of $\sum_{r=0}^{\min(6,m)}{6\brack r}_2$.
This permits parameters that could give a larger center and
also omits the further reduction by changes of basis of $Q$.
For the nonabelian central quotients together, the computation uses
the entire count of groups of order 1024 as an upper bound on
the number of types. [Horn's group-count data](https://groups.quendi.de/)

## Extending the kernels to order $2^{17}$

For a fixed $E$ apply the action and lift counts from the
[rank-seven order-65536 proof](rank_seven_65536.md), with the
restriction exponent $u$ just established. A rank-$s$ action on
the center lifts to at most
$\sum_{r=0}^{\min(u,7-s)}{u\brack r}_2 2^{(u-r)s}$
elementary abelian outer images. The relevant Sylow involution
counts for each center type come from the
[order-128 enumeration](rank_seven_16384.md).

If the center is elementary, the cohomology exponents from that
proof are 196 for the trivial action and at most 91, 126 and
161 when the largest deviation rank of an action element is
three, two and one, respectively. Indeed if the difference
$\tau-1$ has rank $j$, the fixed logarithm is $7-j$ and the
positive cyclic cohomology logarithm is $7-2j$, giving the
exponent $196-35j$. Count candidate elements in the rank-two
case only among the 9,208 Sylow involutions of deviation rank
at most two. For deviation rank one, count the common-image or
common-functional groups before applying the lift bound.

For a nonelementary center, the identity and negation cases
give exponent $28e$. If an involution has both images
$(\tau-1)Z$ and $(\tau+1)Z$ of order at least four, the fixed
and cyclic logarithms are at most five and three, giving
exponent 126. Otherwise every action element has difference
from the identity or negation of image size at most two.
If some minus image has order at least four, the fixed and
cyclic logarithms are at most five and five, giving exponent
140. The candidates for that case lie in the union of the
two small-deviation neighborhoods. Finally, if all nonzero
minus images have order two, use fixed logarithm at most six,
cyclic cohomology logarithm at most $e$, and the rank-one
action-group count. These cases give the four terms of the
nonelementary-center extension bound.

The computation sums the type counts times these bounds for the
elementary central quotient. It adds the largest per-type
bound for the nonabelian central quotients times the count
of all groups of order 1024. The bounds give the stated
strict inequality using integers.
