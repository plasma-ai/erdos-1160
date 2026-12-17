# The rank-seven branch with Frattini center of order 256

Let $P$ have order $2^{17}$ and Frattini rank seven. Put $E=\Phi(P)$,
$Z=Z(E)$, and $V=P/E\cong C_2^7$. Here we bound the number of such
groups with $|Z|=2^8$. The quotient $E/Z$ has order four and is
noncyclic, hence is elementary abelian.

## Counting kernels and actions

Fix the abelian group $Z$ of rank $e$, given by a partition of eight.
Choose lifts $x,y$ of a basis of $E/Z$. Their squares modulo $2Z$ and
their commutator in $Z[2]$ determine the isomorphism class after changes
of lifts. For the $m$ cyclic factors of any fixed exponent, the
corresponding three binary vectors have a simultaneous
$\mathrm{GL}(m,2)$ action induced by automorphisms of $Z$. The orbit of
the three vectors is determined by the kernel of their map from
$\mathbb F_2^3$. This gives at most
$\sum_{r\le\min(m,3)}{3\brack r}_2$ choices per exponent. Taking their
product bounds the number of kernels $E$ with this center.

For each $E$ an outer action of $V$ is determined up to change of
basis by its image, an elementary abelian subgroup of rank at most
seven. Conjugate it into a fixed Sylow 2-subgroup of
$\operatorname{Out}(E)$. Inside this Sylow, the kernel of restriction
to $Z$ has order at most $2^{2e-1}$. An automorphism fixing $Z$
pointwise induces an element of $\mathrm{GL}(2,2)$ on $E/Z$, whose
2-part is two. An automorphism inducing the identity on both groups
maps into $\operatorname{Hom}(C_2^2,Z)$ by its changes to $x,y$. This
gives at most $2^{2e}$ choices. The inner automorphism group has order
four and fixes $Z$ pointwise, giving the claim. This is the index-four
case of the action bounds in the
[preceding rank-seven proof](rank_seven_65536.md).

Put $u=2e-1$. For a given elementary abelian image of rank $s$ in
$\operatorname{Aut}(Z)$, the number of its possible lifts to an outer
action image is at most
$$
\sum_{0\le r\le\min(u,7-s)}{u\brack r}_2 2^{(u-r)s}.
$$
The Gaussian coefficient bounds the choices of the elementary abelian
kernel of rank $r$ by counting ordered bases. For each chosen kernel
and basis of the rank-$s$ image, there are at most $2^{u-r}$ cosets
for each lift. An image contained in a collection of $I$ involutions
including the identity has at most
$\prod_{i<s}(I-2^i)/|\mathrm{GL}(s,2)|$ choices at rank $s$ when
$2^s\le I$, again by counting ordered bases.

## Bounding the extensions

For each outer action, the number of extension classes is at most
$|H^2(V,Z)|$. The trivial action on $Z$ gives $2^{28e}$. If some
element of $V$ acts as an involution $\tau$, put
$a=\log_2|(\tau-1)Z|$ and $b=\log_2|(\tau+1)Z|$. The fixed group has
log size $8-a$. Positive cyclic cohomology groups for this involution
both have size $2^{8-a-b}$ and are elementary abelian subquotients of
$Z$, so their ranks are at most $e$. Splitting off the cyclic
subgroup and using the degree-two cohomology filtration gives
$$
\log_2 |H^2(V,Z)|\le 21(8-a)+7\min(e,8-a-b).
$$
The degree-two term for the six remaining generators is bounded by
the number of squares and commutators. The two positive cyclic terms
contribute at most six and one copies of the cyclic cohomology rank.
See the [cohomology bound](corank_four_bounds.md).
Since $(\tau-1)Z\subseteq(\tau+1)Z+2Z$, we have
$b\ge\max(0,a-(8-e))$. Substitution gives an upper bound decreasing
with $a$.

Count the actions in four cases. If the action on $Z$ is trivial,
use the lift count at $s=0$. If every nonidentity action has $a=1$,
use the rank-one image count $2(2^e-1){e\brack s}_2$, or
$2(2^e-1){e-1\brack s}_2$ for elementary abelian $Z$, with the
cohomology bound at $a=1$. This image count follows as in the
preceding proof. Writing $\tau=1+z\lambda$, commuting distinct
rank-one differences have zero compositions. Their products
therefore add the differences. For the sum to have rank at most
one, two differences have a common image or a common functional.
All differences then share one image or one functional. In the
elementary abelian case, the square-zero condition imposes a further
linear constraint on the vector or functional.

If $a=2$ occurs and no larger $a$ occurs, bound image subgroups with
the Sylow involutions satisfying $a\le2$ and take the cohomology
bound at $a=2$. If some $a\ge3$ occurs, use all the Sylow involutions
and the cohomology bound at $a=3$. These counts overestimate the
number of realizable actions.

The relevant full and restricted involution counts for centers of
order 256 are those in the
[order-256 calculation](rank_seven_32768.md). For the elementary
abelian center, the upper unitriangular matrix recursion supplies the
counts. For $Z=C_4\times C_2^6$ they are the same. Write the difference
from the identity as
$(h,x)\mapsto(2a h+2 b x,c h+d x)$, where $d$ is strictly upper
triangular over $\mathbb F_2$. Its square vanishes exactly when
$bd=0$, $dc=0$, $bc=0$, and $d^2=0$. These are the square-zero
conditions on the strictly upper triangular matrix with block rows
$(0,b,a)$, $(0,d,c)$, and $(0,0,0)$. Its rank is the rank of the
difference. Thus both the full and restricted counts agree for the
two types.

The [integer computation](rank7_center256.py) sums over all centers and
the four action cases. Its exact upper bound is
$$
170642712370776794261633738756096245228345537310994741674810411896689347863432209035610601193209856 < 2^{327}.
$$
