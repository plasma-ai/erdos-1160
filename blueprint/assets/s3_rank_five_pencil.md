# Cohomology for a rank-five first commutator layer

Let $P$ be a finite 2-group of class $c\ge3$, with order $2^n$, generator
rank $d$ and derived order $2^k$. Assume $d(\gamma_2(P)/\gamma_3(P))=5$.
Write $s=n-d-k$, $L_i=\gamma_i(P)/\gamma_{i+1}(P)$, $\overline L_i=L_i/2L_i$
and $\kappa=\sum_{i\ge2}\dim\overline L_i$. First work in the graded Lie
ring reduced modulo two. The bracket takes values in $\overline L_2$ and
factors through $W=(P/Z(P))^{\rm ab}/2(P/Z(P))^{\rm ab}$. Let $A$ be the
five-space in $\Lambda^2W^*$ dual to the bracket, and let $\epsilon$ be its
support dimension. The support of a form space is the span of contractions
of its forms. Put

$$J=\ker(A\otimes W^*\longrightarrow\Lambda^3W^*),\qquad b\otimes x\longmapsto x\wedge b.$$

The transpose of the bracket into $\overline L_3$ has image in $J$.
When $\epsilon\le15$, use the projected multiplier estimate with the graph
bound at support $\epsilon$. The following argument controls larger
supports. [Projected multiplier estimate and graph bound](s3_rank_three.md)

## Support bounds for a single relation

For a rank-$t$ tensor in $J$, choose independent forms $b_1,\ldots,b_t$
and independent coordinates $x_1,\ldots,x_t$ with $\sum_i x_i\wedge b_i=0$.
Set $X=\langle x_1,\ldots,x_t\rangle$. Comparing exterior components in a
complement to $X$ gives

$$b_i=\beta_i+\sum_j x_j\wedge p_{ij},\qquad \beta_i\in\Lambda^2X,\quad p_{ij}=p_{ji}.$$

The support of the $b_i$ contains $X$ since projecting the relation
outside the support annihilates each coordinate there. Contractions
then show that its support equals $X+Y$, where $Y$ is the span of the
$p_{ij}$. In particular the support dimension $h$ is at most $t(t+3)/2$.
Identify $Y=\operatorname{Sym}^2(X)/Q$ by sending $x_ix_j$ to $p_{ij}$.

For a $u$-space of forms within this relation, choose it as the span of
the first $u$ forms by changing the dual bases in the relation. Its
support projects modulo $X$ onto a space containing the $p_{ij}$ with
$i\le u$, so the projection has dimension at least

$$p=\max\{0,h-t-\tbinom{t-u+1}{2}\}.$$

Contractions against dual coordinates of $Y$ give pure $X$ vectors. For
each of the first $u$ forms the dimension of their span equals the
dimension spanned by the corresponding row of $p_{ij}$. The sum of the
dimensions of those rows is at least $p$. Consequently their joint
pure $X$ span has dimension at least $\lceil p/u\rceil$. Together the
projection and pure $X$ parts give support at least $p+\lceil p/u\rceil$.

## Uniqueness and the vanishing of the fourth layer

Suppose the form space of a relation has rank $t=5$ and support at least
17, or rank $t=4$ and support at least 12. Then $q=\dim Q$ is at most
3 or 2, respectively. Every other relation on these same forms has
coordinates in $X+Y$ by projection outside the support. Let $u_i$ be
their $Y$ components. Comparing components with one $X$ coordinate
gives $\sum_i(x_i z)\wedge u_i=0$ in $\Lambda^2Y$ for each $z\in X$.
If $z$ divides no nonzero element of $Q$, the vectors $x_i z$ are
independent in $Y$. Projection to cross terms with their complement
forces each $u_i$ to belong to the image of $zX$.

Every nonzero quadratic has at most two different linear factors, so
at least $(2^t-1)-2(2^q-1)$ nonzero $z$ satisfy the independence condition.
A nonzero coset $u_i$ has $2^q$ representatives and can lie in the image
of $zX$ for at most $2^{q+1}$ distinct $z$. For $(t,q)=(5,3)$ the two
bounds are 17 and 16, and for $(4,2)$ they are 9 and 8. They force
$u_i=0$. The coordinates of the second relation now have the form
$T x_i$ for a linear operator $T$ on $X$. The components with two $X$
coordinates imply that the span of the values $z\wedge Tz$ has dimension
at most $q$. If $T$ is nonscalar, some $z,Tz$ are independent. Their
wedge and the polarizations against a basis of $X/\langle z,Tz\rangle$
give at least $t-1$ independent values, since their $Tz$ cross terms
are independent. Since $t-1>q$, the operator is scalar. This proves
that the relation space on these forms has dimension one.

If that space supplies all the relations, the annihilator of the $t$
forms in degree two is central in the reduced graded Lie ring. Quotient
by it, which preserves degrees one, three and four. Choose $a_3$
spanning $\overline L_3$. Then $[a,u]=(a\cdot x(u))a_3$ in the quotient,
where $a$ is a degree-two coordinate vector and $x(u)=(x_i(u))_i$.
For $z$ annihilating $X$, the degree-two bracket with $z$ is
$B(u,z)=Z(z)x(u)$, with symmetric matrix $Z(z)=(p_{ij}(z))$. The matrix
space has dimension $h-t>\binom t2$. Write $\lambda(z)=[a_3,z]$.
Jacobi gives

$$[a,Z(z)x]=(a\cdot x)\lambda(z).$$

Setting $a=Z(z)x$ shows that $\lambda(z)=0$ whenever $Z(z)$ has
nonzero diagonal. These matrices span the matrix space, since the
zero-diagonal symmetric space has dimension $\binom t2$. The same
conclusion holds in the kernel of $Z$ by adding a lift with nonzero
diagonal. Thus $\lambda$ vanishes throughout the annihilator of $X$.
The images of the matrices span degree two because otherwise every
matrix kills a common nonzero vector. The space of symmetric matrices
killing a specified nonzero vector has dimension $\binom t2$. The
displayed Jacobi equation therefore gives $[\overline L_2,\overline L_2]=0$
in the quotient. Apply Jacobi to two vectors whose $x$-images are
independent and choose $a$ to isolate either coefficient. It follows
that $\lambda=0$, so $\overline L_4=0$. The class is three and $\kappa=6$
in both large-support cases. [Rank-three fourth-layer argument](s3_rank_three.md#rank-three-refinement)

## A rank-five relation on support 16

Here $Q$ has dimension four. For a second relation, let $U$ be the span
of its outside coordinates $u_i\in Y$ and let $r=\dim U$. In the
quadratic-generator space put

$$S=\left\{\sum_i\lambda(u_i)x_i:\lambda\in Y^*\right\}.$$

The exterior equation with one $X$ coordinate, evaluated against
$\lambda\wedge\eta$ for $\eta\in\operatorname{ann}(U)$, implies that
the image of the product space $S X$ in $Y$ lies in $U$. Since
$\dim S X=5r-\binom r2$, this gives $4\ge4r-\binom r2$. Hence
$r\le1$. If $r=1$ and $S=\langle b\rangle$, then $Q\subset bX$ and
$U$ is the image of $bX$ in $Y$. The line of $b$ is unique, because
two distinct such product spaces intersect in a line. Thus the space
of possible outside coordinate tuples has dimension at most one.

For relations with all coordinates in $X$, use the transpose $V$ of
the coordinate operator in the chosen bases. Comparing the terms
with two $X$ coordinates gives the polynomial condition

$$\Delta_V(a,b)=V(a)b+V(b)a\in Q\qquad(a,b\in X).$$

Suppose $V$ is nonscalar and choose $a$ with $V(a)$ independent of $a$.
Modulo the ideal generated by $a$, the values $\Delta_V(a,b)$ span
the four-space of products with the image of $V(a)$. This is the
whole image of $Q$ there. Consequently $Q$ vanishes modulo the ideal
generated by $K=\langle a,V(a)\rangle$. The condition on $\Delta_V$
shows that $V(K)\subset K$ and the induced operator on $X/K$ is scalar.
Indeed use one argument in $K$ for the first conclusion. For the
second, in the polynomial ring of $X/K$, independence of two linear
forms and the equation $V(a)b+V(b)a=0$ force preservation of their
individual lines.

Subtract this scalar from $V$. The resulting operator has image in
$K$. If its rank were two, the $\Delta_V$ values would contain all
products $(\operatorname{im}V)(\ker V)$. The product space of subspaces
of dimensions two and three has dimension $6-\binom j2\ge5$, where
$j$ is their intersection dimension. This contradicts $\dim Q=4$.
Thus the deviation from the scalar is of rank one, of the form
$w\otimes\phi$. Its $\Delta_V$ image is exactly $w\ker\phi=Q$.
The common linear factor $w$ of this four-space is unique, as is
$\ker\phi$. Over $\mathbb F_2$ they determine $w\otimes\phi$.
The inside relation space has dimension at most two, including
scalar operators. Adding the outside dimension gives $\dim J\le3$.

## Active form spaces at support at least 16

Let $A_0$ be the span of the form spaces of all relations. Suppose
$\epsilon\ge16$ and no relation has rank five.

If a rank-four relation exists, let $B$ be its four-space of forms, of
support $h\le14$. A distinct rank-four space meets $B$ in a three-space.
Apply the common-support bound above with $t=4,u=3$ to the relation
of greater support $h$. The union support is at most

$$2h-\max\{3,(h-5)_++\lceil(h-5)_+/3\rceil\}\le15$$

for $h\le13$. Here $y_+=\max(y,0)$, and every three-space of forms
requires support at least three. At $h=14$ the full symmetric product
space survives, so even one row has pure $X$ contraction span of
dimension four. The common support is then at least thirteen and
the union is again at most fifteen. The two spaces would span $A$,
so they cannot occur.
A rank-three space outside $B$ meets it in a two-space. Their union
support is at most $h+9-\max\{3,(h-7)_++\lceil(h-7)_+/2\rceil\}\le15$.
A rank-two space outside $B$ meets it in a line, and their union is
at most $h+5-\max\{2,2(h-10)_+\}\le15$. A rank-one space adds at most
two dimensions to $h$. It can occur outside $B$ only at $\epsilon=16$,
where the support of $B$ has dimension fourteen and the new form is
supported on a disjoint two-plane. Comparison of mixed exterior
components across the two supports shows that $J$ is the direct sum of
the relation spaces on them. Its dimension is $1+2=3$. If the rank-one
space does not occur outside $B$, then $A_0=B$. If its support is at
least twelve, apply the uniqueness and fourth-layer argument above.

Now suppose every relation has rank at most three. A pair of distinct
rank-three form spaces meeting in a line would span $A$ on support
at most fourteen. Indeed, if their supports are both at most seven,
their union has dimension at most $7+7-2$. Otherwise the common form
has rank at least four because a relation of support eight or nine
has at most one missing symmetric cross coefficient. Thus every pair
meets in a two-space. Such a pair
spans a four-space supported on at most eleven dimensions. Indeed the
common two-space has support at least three, six or eight when the
greater individual support is at most seven, eight or nine,
respectively. These are the single-relation support bounds above for
$t=3,u=2$. If there is a third rank-three space outside their sum,
it meets both in the same two-space. Different intersections would
span the third space and place it inside the sum. The three spaces
therefore share a two-space and have total support at most
$3\cdot7-2\cdot3$, $3\cdot8-2\cdot6$ or $3\cdot9-2\cdot8$. This is
incompatible with $\epsilon\ge16$. A rank-two or rank-one space outside
the pair sum adds at most three support dimensions, also impossible.

If there is only one rank-three space, adding rank-two or rank-one
spaces to grow from dimension three to five costs at most six support
dimensions. An addition of one form dimension costs at most three,
and an addition of two costs at most five. Thus the total would be at
most fifteen. To grow to dimension four costs at most two for a line.
For a rank-two addition, when the original rank-three support is at
most seven, the new support is at most $7+5-2=10$. When that support
is eight or nine, every form in it has rank at least four. Its cross
map is multiplication by a nonzero element of $X$ modulo a space of
dimension at most one, so at least two independent cross coordinates
remain. The union is then supported on at most $9+5-4=10$ dimensions.

With only rank-two or rank-one relations, start with a plane supported
on at most five dimensions if available. Each addition of one form
dimension costs at most three, and each addition of two costs at most
five. Growing to dimension five would cost at most fourteen dimensions
in total. Growing to dimension four costs at most eleven. The rank-one
case alone is bounded by two support dimensions per form. This proves
that whenever only rank-at-most-three relations occur, $A_0$ has
dimension at most four and support at most eleven.

## The multiplier bound

If $A_0$ has support $h\le11$, the graph bound on $A_0$ gives
$\dim J\le14$. A vector annihilating its support has bracket with
degree one inside the central annihilator of $A_0$ in degree two, and
commutes with all higher degrees. In every Jacobi tensor map $\Psi_i$
for $i\ge3$, putting it in the last slot gives its tensor product
with simple commutators spanning $\overline L_i$. The second map has
rank $5\dim W-\dim J$. After removing the tensor with the annihilator,
the rank of each higher map has a further contribution of at least
$\max(0,h-i)$. Choose a nonzero weight-$i$ simple bracket on lifts of
basis vectors of the quotient by the annihilator. Such brackets span
because those involving the annihilator vanish. Appending each unused
basis vector produces an independent tensor by projection onto its
unused coordinate. Thus the excess in the multiplier estimate is at
most

$$(\kappa-5)h-\kappa+14-\sum_{i=3}^c\max(0,h-i).$$

This expression is nondecreasing in $h$ because $\kappa\ge c+3$.
At $h=11$ it is below the projected graph bound evaluated at support
11, since the rank-five graph bound there is $5\cdot11-20=35$.

For a rank-four active space supported in dimension at least twelve,
the fourth-layer argument gives $\kappa=6$ and $\dim J=1$. The same
expression before the additional subtraction is at most 9. For the full rank-five
relation at global support at least seventeen, the projected bound
with Jacobi rank $5\epsilon-1$ and $c=3,\kappa=6$ gives excess $-2$.
Both outcomes are covered by the projected graph term at support 11,
which gives excess 17 when $c=3,\kappa=6$. The remaining branch at
support 16 has $\dim J\le3$, so uses projected Jacobi rank 77.
For class three it can occur only if $\kappa\le8$, because
$\dim\overline L_3=\kappa-5\le\dim J$.

For non-elementary layers apply the estimates to the reductions of
the Jacobi tensors modulo two. In the original tensors, the remaining
logarithmic order above reduction modulo two is at most
$s(k-\kappa)$, since $(P/Z(P))^{\rm ab}$ has at most $s$ non-elementary
factors. The extra contribution from the multiplier of the
abelianization is at most $\binom s2$. The multiplier inequality
divides by $2^k$ rather than $2^\kappa$. The total correction to the
reduced estimate is therefore at most $\binom s2+(s-1)(k-\kappa)$.
Every graded layer has exponent at most $2^{1+\lfloor s/2\rfloor}$,
because each bracket of two distinct cyclic generators has order at
most the smaller cyclic order and the later layers are generated by
brackets. Hence $\kappa\ge\lceil k/(1+\lfloor s/2\rfloor)\rceil$, and
also $\kappa\ge c+3$. The [integer helper](s3_rank_five_pencil.py)
takes the maximum over those reduced orders and adds the standard
abelianization term $\binom{d+1}{2}$.
