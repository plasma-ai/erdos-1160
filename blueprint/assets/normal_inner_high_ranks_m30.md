# Normal Sylow bounds from rank fourteen

The [integer computation](normal_inner_high_ranks_m30.py) counts the
normal-Sylow contribution at order $3\cdot2^{m-2}$ for
$14\le d<m-13$. Together with the
[small-Frattini comparison](normal_high_ranks_m30.md), it gives an
exact upper bound on all ranks at least fourteen for $30\le m\le33$.
The same recurrence accepts larger target orders and provides
profile counts for further comparisons.

## Cut the central quotient chain at class two or three

At seed order $2^{d+10}$, classify the quotients by the previous
[class-specific seed bounds](normal_ranks_fourteen_fifteen_m28.md).
Write $k=\log_2|P'|$, $c=\operatorname{cl}(P)$,
$f=d(P'/\gamma_3(P))$ and $s=n-d-k$ for a quotient of order $2^n$.
As in the preceding comparisons, begin with a central order-two
quotient in the last nonzero lower central layer. The rank and
excess stay constant as the order and derived order drop.

For excess at most one, group all consecutive lifts within a
lower central layer. Count class-two groups directly at the
target order. For a chain that encounters class three at or
above the seed order, start from its largest such quotient.
For excess at least two, start chains encountering class two
at or above the seed order from their largest class-two
quotient. Subsequent grouped lifts from that quotient increase
class. Other groups use the previous seed counts and the
smaller of the grouped and single-step continuation bounds.
The predecessor of a nonabelian group on a chain reaching an
abelian quotient necessarily has class two, so the abelian
targets can be counted separately by partitions.

For the larger-excess seeds with excess two and first rank two,
count the elementary and non-elementary first commutator layer
types separately. The elementary type forces every subsequent
layer to be elementary and is preserved by taking quotients in
the last layer for groups of class at least three. Keep this
information for every lift of these seeds. In the direct seed
count use the same elementary refinement when counting each
entire layer. For the non-elementary type, count the first
layer by the same automorphism quotient as in class two, and
use the central abelian kernel count for subsequent layers.
The exponent of a layer bounds that of the next layer. The
logarithmic order of each kernel in the direct seed count
therefore caps the cyclic exponent of all later layers.

## Class-two counts

For excess zero, the Frattini group is the elementary central
derived subgroup. Use the rectangular shear orbit count.
For excess one the derived subgroup is still elementary.
Its transgression counts it by a Gaussian coefficient in
$H^2(C_4\times C_2^{d-1},\mathbb F_2)$.

For larger excess, fix the type of the abelianization $A$ and
of the derived group $K$. Its central extensions are counted
by $H^2(A,K)$. The commutator map $\bigwedge^2A\to K$ is onto
when the extension has derived subgroup $K$. An automorphism
of $K$ that fixes the class must fix this map, hence is the
identity. Divide the cohomology order by $|\operatorname{Aut}K|$.
The universal coefficient formula gives the cohomology order
as the product of $2^{\min(a,b)}$ over the exponent pairs of
the cyclic factors of $A$ and $K$, and of $\bigwedge^2A$ and $K$.
The factors of the exterior square are the pairwise minima
of the cyclic exponents of $A$. A quotient of prescribed rank
can use at most the largest that many exponents. The
automorphism formula counts all endomorphisms and multiplies
by the proportion with invertible diagonal blocks modulo two.
For elementary $K$, use the transgression Gaussian directly.

## Orbits in the kernel of a fixed action

For a fixed action of $V=C_2^d$ on an abelian coefficient group
$F$, let $V_0$ be its kernel, of dimension $t$. A choice of
complement gives an action-preserving copy of
$\operatorname{GL}(V_0)$ in $\operatorname{GL}(V)$. Choose a
nonzero invariant $z\in F[2]$ and an additive functional on
$F[2]$ taking $z$ to one. Restrict an extension to $V_0$, apply
the commutator pairing, and compose with this functional.
The resulting map from $H^2(V,F)$ to scalar alternating
forms on $V_0$ is equivariant and surjective. For surjectivity,
inflate an arbitrary cocycle from $V_0$ along the projection
and give it coefficient $z$. Its fibers are cosets of a fixed
kernel. The target has dimension $\binom t2$ and its forms
have $\lfloor t/2\rfloor+1$ orbits, indexed by their rank.
Thus a cohomology upper bound can be divided by $2^{\binom t2}$
and multiplied by that orbit count.

If $z\notin 2F$, choose the functional on all of $F$ and use
the extension's quadratic square map instead. The target has
dimension $\binom{t+1}2$. For polar rank $2r$, a nonzero
restriction to the radical gives one orbit, since shifting a
symplectic basis by radical vectors removes the square values
on that basis. When the restriction to the radical vanishes
there are two Arf classes for $r>0$ and one class for $r=0$.
This gives $1+2\lfloor t/2\rfloor+\lceil t/2\rceil$ orbits.

For class-three groups with elementary abelianization, the
coefficient group is $F=P'$. The action differences lie in
$\operatorname{Hom}(F/B,B)$ with $B=\gamma_3(P)$, as in the
[rectangular count](class_three_rank_action_m26.md).
Keep the dimension of the action image in each ordered-basis
count so the orbit bound can be applied term by term. When
the rank of $2F$ is smaller than $\dim B$, choose $z$ outside
$2F$ and use quadratic orbits. If the action image has
dimension larger than the maximum matrix rank, the minor
polynomial argument gives two distinct maximal-rank pivots.
At most one equals the doubling map, so an available pivot
has a nonzero norm. The normalized first-rank-five terms
condition on the rank of the norm as before.

In third width one, action images are subspaces of the dual
of $F/B$. For fixed rank the doubling stabilizer gives at
most one orbit if doubling is zero, and at most two otherwise,
according to whether the subspace contains the doubling
functional. Norm zero requires that the image be just its
one-dimensional span. In third width two a maximal-rank-one
image has a common functional and image rank two, since its
matrix images span $B$. The doubling stabilizer has at most
two orbits on possible nonzero functionals. For doubling rank
one the norm can be chosen of rank two when the functional
is outside the row space of doubling. For doubling rank two
it can always be chosen of rank two. If the functional lies
in that row space, pick a nonzero image vector in the kernel
of the associated functional on $B$, so the rank-one update
acts invertibly on the image of doubling. Excess one uses
the [separate rectangular count](slack_one_class_three_m30.md).

In class four, apply these orbits to the existing normalized
maximal-rank-two pair of commuting action differences. Its
regular block supplies a fixed vector in the last layer.
The sum of the two distinguished images is the three-space
spanned by the two middle vectors and the last vector of
the regular block. The projection of every other image to
the six-dimensional trivial summand is generated by the
first column of that difference. These projected vectors
span a space of dimension $10-f-3$. Normalize this space
using the linear group of the trivial summand and restrict
the corresponding first column to it. Thus there are at
most $2^{9+10-f-3}$ candidates per basis completion, in place
of $2^{15}$.
For the order-four-factor coefficient group, exactly one line
choice per compatible hyperplane makes that vector lie in
$2F$. Those flags use alternating orbits. The other flags and
the elementary coefficient group use quadratic orbits. For
the two- and three-factor exponent-four types, an action
fixing $F[2]$ has differences that kill $F[2]$ and take values
there, so the products of any two differences vanish. Such
an action cannot yield class four. In the involution-profile
count retain only the levels up to the largest cohomology
exponent associated with an element moving $F[2]$.

For $F=C_8\times C_2^7$, treat actions fixing $F[2]$ separately.
Such automorphisms send a high generator $x$ to $a x+u$ with
$a\in\{1,3,5,7\}$ and $u\in C_2^7$. They form a vector space
of dimension nine. A class-four action has an element with
$a\in\{3,7\}$, since otherwise every difference kills the
images of all differences. Its difference has log order two
and its norm has log order at least one unless it is inversion.
Inversion alone is one action type. If inversion occurs with
another element, that element or its product with inversion
gives a non-inversion element with $a\in\{3,7\}$.
For every dimension there are at most $200$ action types
under the general linear group of the elementary summand.
Choose the projection to the two-dimensional high action
space, the dimension of the kernel in the elementary space,
and the kernel of the resulting map from the chosen projection
into the remaining elementary quotient. The numbers of choices
are at most five, eight, and five, respectively. The orbits
then give the cohomology factors used by the computation because
the action fixes the elementary summand pointwise.

For class at least five with elementary $F$ or one order-four
factor, some product of three commuting square-zero action
differences is nonzero. This supplies a regular eight-dimensional
block, by applying products of complementary subsets to check
independence of the eight vectors generated by a pivot vector.
Each factor has rank at least four. With one order-four factor,
the restriction of such a difference to $F[2]$ has rank at
least three. This gives the respective maximal-rank and
torsion-profile cuts. In the other counted exponent-four and
exponent-eight types, an action fixing $F[2]$ lowers the
torsion filtration at each difference, so its three-fold
products vanish. A class at least five therefore requires
an element moving the torsion subgroup.

## Rank of the higher tensor maps

Let $L_i=\gamma_i(P)/\gamma_{i+1}(P)$ and let $\delta$ be the
rank of $(P/Z(P))^{\mathrm{ab}}$. Reduce each tensor map
$\Psi_i$ modulo two in both factors. Choose a basis of the
first factor $L_i/2L_i$ consisting of simple commutators $w_j$
on lifts of the basis generators of the second factor. Let
$U_j$ contain all coordinates used in the first $j$ choices.
Then $\dim U_j\le ij$. For each basis vector $z$ outside
$U_j$, put $z$ last in the tensor map on the arguments for
$w_j$. The term with second coordinate $z$ is $w_j\otimes z$.
All other second coordinates belong to $U_j$.

These vectors are independent. For a proposed relation use
the largest index $j$ occurring and project the second
factor modulo $U_j$. The surviving terms are independent
tensors $w_a\otimes z$ with $z$ outside $U_j$. This removes
the entire last block. Descending gives the claim. Thus the
rank loss in degree $i$ is at least
$\sum_{j=1}^{d(L_i)}\max(0,\delta-ij)$, refining the
one-commutator bound. [Rai, Proposition 2.1](https://arxiv.org/html/2301.09101)

If $L_i$ has logarithmic order $b_i$ then its rank is at least
$\lceil b_i/e\rceil$, where $e=1+\lfloor s/2\rfloor$. This is
because the second largest cyclic exponent in the
abelianization is at most $e$, which bounds the first
commutator layer and then every later layer. The log order
of $L_2$ is at most $\min(ef,f+\binom s2)$, from the exterior
square of the abelianization. Minimize the total higher
tensor loss over the positive layer widths of the remaining
derived order and combine it with the previous graph bound
for $\Psi_2$. This optimization is valid also for non-elementary
layers because a lower bound on a mod-two image is a lower
bound on the image order.
The minimum is tightened by requiring the maximum cyclic
exponent to be nonincreasing from one layer to the next.
Using the largest allowed first-layer order gives the smallest
possible total order of the later layers. To compare with an
actual greater total, trim its widths from the deepest layer
back toward weight three, leaving every trimmed later layer at
width one before changing the preceding layer. This never
increases a loss, since lowering an exponent cap does not affect
the rank bound of those width-one layers. It also preserves the
third-layer rank ceiling in the pencil cases.

For first rank two with larger excess, the rank-two pencil
argument applies to the graded Lie ring modulo two. Low
support three or four uses the full common radical and the
corresponding second-layer image ranks. On support five a
rank-two relation gives a one-dimensional Jacobi kernel.
If the support is at least five and only rank-one relations
occur, there is just one decomposable active form. Its
support is two and the Jacobi kernel dimension is at most
two. Its radical annihilates all higher brackets modulo two.
In each case project away from the radical when using the
independence argument, then add its tensor with the full
layer rank back into the loss. The third-layer rank is at
most the corresponding Jacobi kernel dimension.

The rank-four pencil estimate for elementary layers also uses
multiple simple commutators. With small joint support, use the
full common radical as before. With large support, apply the
same additional higher-map losses on the support of the active
forms of the Jacobi kernel, because the higher simple brackets
vanish on its annihilator.
