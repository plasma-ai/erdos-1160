# Cohomology with a rank-four first commutator layer

Let $P$ be a finite 2-group of class $c\ge3$ with minimum generator number $d$.
Set $k=\log_2|P'|$, $D=\binom{d+1}2$, and $L_i=\gamma_i(P)/\gamma_{i+1}(P)$.
Assume $\dim L_2=4$, with elementary abelianization or one cyclic factor of
order four and all others of order two. The [program](rank_four_pencil_m28.py)
strengthens the central lift exponent for this profile.

Use the projected multiplier inequality from the
[rank-three pencil proof](s3_rank_three.md).
With one order-four factor, all layers of degree at least two are still
elementary by multilinearity of commutators. Their tensor factors with
$(P/Z(P))^{\mathrm{ab}}$ therefore reduce modulo two. The multiplier of
$P/P'$ still has order $2^{\binom d2}$. Put
$W=(P/Z(P))^{\mathrm{ab}}/2(P/Z(P))^{\mathrm{ab}}$. Let
$A\subset\Lambda^2W^*$ be the four-space dual to the bracket. The support
of forms is the span of their contractions. Write $\epsilon$ for the
support dimension of $A$. The dual Jacobi relation space $J$ is the kernel
of wedge on $A\otimes W^*$. Its dimension bounds $\dim L_3$. If
$\epsilon\le11$, use the projected multiplier inequality with the graph
bound evaluated at $\epsilon$.

## Full rank relations on large supports

This calculation applies to $t=3$ with support at least eight and to $t=4$
with support at least twelve. Suppose $t$ independent forms $b_i$ have a
relation $\sum_i x_i\wedge b_i=0$ with independent $x_i$. Put
$X=\langle x_1,\ldots,x_t\rangle$. Comparing exterior components with one
or two factors in $X$ gives

$$b_i=\beta_i+\sum_j x_j\wedge p_{ij},\qquad
\beta_i\in\Lambda^2X,\quad p_{ij}=p_{ji}.$$

The $p_{ij}$ lie in a complement of $X$. Let $Y$ be their span. Independence
of the forms puts every coordinate covector of every relation in the forms'
support, by projecting outside it. Thus the support contains $X$.
Contraction against the dual coordinates of $X$ puts every $p_{ij}$ in the
support, so it equals $X+Y$. Identify $Y=\operatorname{Sym}^2X/Q$ by
sending $x_ix_j$ to $p_{ij}$. The dimension of $Q$ is at most one for $t=3$
and two for $t=4$.

For another relation $\sum_i y_i\wedge b_i=0$, let $u_i$ be the $Y$
components of $y_i$. The terms in $X\wedge\Lambda^2Y$ give
$\sum_i (x_iz)\wedge u_i=0$ for every $z\in X$, with products modulo $Q$.
If $z\ne0$ divides no nonzero element of $Q$, the vectors $x_iz$ are
independent. Projecting to cross terms with their complement shows each
$u_i\in zX$ modulo $Q$. There are at least five eligible $z$ for $t=3$
and at least nine for $t=4$, since a nonzero quadratic has at most two
distinct linear factors. The two or four representatives of a nonzero
$u_i$ have at most four or eight distinct possible factors $z$. Hence all
$u_i=0$.

Write $T(x_i)=y_i$ in $X$. The terms with two factors in $X$ give
$\sum_{i,j}(y_i\wedge x_j)\otimes x_ix_j\in\Lambda^2X\otimes Q$.
Evaluating in the coordinates of $z$ shows that the span of $z\wedge Tz$
has dimension at most $\dim Q$. A nonscalar $T$ would give $z,Tz$
independent for some $z$. The span contains $z\wedge Tz$ and the
polarizations $z\wedge Tu+u\wedge Tz$. The polarizations for a basis of
$X/\langle z,Tz\rangle$ have independent cross terms along $Tz$, so the
span has dimension at least $t-1$, exceeding $\dim Q$. Thus $T$ is scalar
and the kernel on the $t$ forms is one-dimensional. When $t=4$ the support
is at most fourteen, since there are ten $p_{ij}$.

## Rank at most three on a large support

Suppose $\epsilon\ge12$ and that every relation has tensor rank at most
three. Let $A_0$ be the span of the form spaces of all relations. A rank-two
relation has form support at most five by the symmetric normal form, and
rank one uses a decomposable form of support two.

If a rank-three relation exists, let $B\subset A$ be its form three-space.
Its support is at most nine. If the support is eight or nine, every nonzero
form in $B$ has rank at least four. Its cross map is multiplication by a
nonzero element from $X$ to $\operatorname{Sym}^2X/Q$, of rank at least two.
Contraction by dual coordinates of the complement gives that many
independent pure $X$ directions, and the projection of contractions by
dual coordinates of $X$ gives that many independent directions modulo $X$.

A form two-space in $B$ has support at least six if $B$ has support eight,
or at least eight if $B$ has support nine. Choose $b_1,b_2$ as a basis of
the two-space. The support projection modulo $X$ contains the five
symmetric $p_{ij}$ with $i\le2$, and hence has dimension at least four or
five, respectively. Contractions of $b_1$ against vectors annihilating
$X$ give a pure $X$ component of dimension at least two or three. Adding
the two dimensions gives the stated lower bounds. Distinct form
three-spaces of rank-three relations intersect in a form two-space. If
both supports have dimension at most seven, the common form two-space
has support at least three. If one support has dimension eight, the
common support has dimension at least six. If one dimension is nine,
the common support has dimension at least eight. In each case the union
of supports has dimension at most eleven. Since two distinct three-spaces
span $A$, they cannot occur when $\epsilon\ge12$.

A relation form plane outside $B$ similarly spans $A$ with $B$, with
total support below twelve. Its common form has support at least two
if the support of $B$ is at most seven, or at least four otherwise by
the cross-map argument. A rank-one form outside $B$ adds at most two
support dimensions and is also impossible. Thus $A_0=B$.

If every relation has rank at most two, begin with a relation plane
of support at most five if one exists. A further plane contributing
one form dimension adds at most three support dimensions, since its
common form has support at least two. A plane contributing two form
dimensions adds at most five, and a relation line adds at most two.
Thus four active form dimensions would have support at most eleven.
This would contradict $\epsilon\ge12$, so $A_0$ has dimension at most
three and support dimension at most eight in this case.

## Multiplier estimate

Let $S$ be the support of $A_0$, of dimension $s$. Every relation lies
in $A_0\otimes S$ by projection outside $S$. If $s\le8$, the graph
bound for a form space of dimension at most three gives $\dim J\le9$.
For three forms the wedge rank is at least $3s-9$ at $s\ge4$.
For one or two forms the corresponding bounds are $s-2$ and $2s-5$.
The smaller feasible dimensions also give $\dim J\le9$. If $s=9$,
there is a rank-three relation on this support, so $\dim J=1$ by the
preceding uniqueness computation.

The annihilator of $A_0$ in $L_2$ centralizes degree one in the graded
Lie algebra, and hence every layer. If $z$ annihilates $S$ in $W$,
then $[L_2,z]=0$ and its brackets with degree one lie in that central
annihilator. Jacobi makes every bracket of weight at least three
containing $z$ vanish. Putting $z$ last in the Ellis, Wiegold maps of
weight at least three gives its tensor with a simple bracket. The
images therefore contain $L_i\otimes\operatorname{ann}(S)$ for
$i\ge3$. The second-layer map has rank $4\dim W-\dim J$. The
multiplier inequality gives the cohomology exponent bound

$$D+(k-4)s-k+\dim J\le D+\max(7k-23,8k-35).$$

The second entry is needed only when $\dim L_3\le1$. If a rank-four
relation exists, apply the projected inequality with second-layer rank
$4\epsilon-1$ and $12\le\epsilon\le14$, using the uniqueness computation.
This case also requires $\dim L_3\le1$. The computation therefore skips both
one-dimensional cases when $c=3$ and $k>5$.
