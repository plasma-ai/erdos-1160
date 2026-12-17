# Elementary lower central layer refinements for the fixed-rank count

Let $L_i=\gamma_i(P)/\gamma_{i+1}(P)$ be the graded lower central
layers of a finite $2$-group $P$. The Sims generating set, selected
relations, and presentation count used below are those of
[Li and Qiao, Sections 2 through 5](https://arxiv.org/html/2610.14509v3).

## Hollowing spaces in codimension one

Let $A$ be $h$-hollowing of dimension $h+j$ in dimension $h+1$,
with $h-j\ge8$, and put $x=2^h$, $y=2^j$. There are $2x-1$
hyperplanes. A rank-two alternating form has three isotropic
hyperplanes. Every such hyperplane contains the radical and
one isotropic line in the two-dimensional quotient. Forms
of larger rank have none. The rank-two forms $S$ therefore
number at least $(2x-1)/3\ge21x/32$, and each covers at most
$2/x$ of the hyperplanes.

There are at most $20xy$ ordered disjoint support pairs by
the support-plane count in the next section. The same
averaging and line selection give a common-line family $T$
of size at least $(21x/32-1-640y/21)/3\ge x/6$.
Since $|T|-3\ge x/7$, at most $70y$ support planes omit
this line. This raises $|T|$ to at least $49x/128$ and
$|T|-3$ to at least $x/3$, so at most $30y$ omit the line.
The forms outside $T$ cover at most $60y/x\le15/64$ of
the hyperplanes. The same complement argument as below
then gives an $h$-dimensional common-factor subspace.

## Hollowing spaces in codimension two

Let $A\le\bigwedge^2 V^*$ be an $h$-hollowing space of dimension
$h+j$, where $\dim V=h+2$ and $h-j\ge9$. Set $x=2^h$ and $y=2^j$.
A rank-two form has $6x-5$ isotropic $h$-spaces. One is the radical.
Every other has a hyperplane in the radical, one of the three lines
in the symplectic quotient, and one of two graph lifts. A rank-four
form has 15 isotropic $h$-spaces, each the inverse image of a
Lagrangian in the four-dimensional quotient. For rank at least six,
the maximum isotropic dimension is less than $h$.

There are $(4x-1)(4x-2)/6$ total $h$-spaces. Hence the two positive
isotropic proportions are at most $9/(4x)$ and $6/x^2$. Let $S$ be the
rank-two forms in $A$. The covering condition and $y/x\le1/512$
give $|S|\ge253x/576\ge7x/16$. For a rank-four sum, the two
decomposable summands give complementary nondegenerate support
planes for its inverse symplectic form. There are 20 possible
first planes, since the ordered symplectic pairs in dimension four
number $15\cdot8$ and six lie in each plane. Thus at most $20xy$
ordered pairs in $S^2$ have disjoint supports.

Some rank-two support meets at least $|S|-1-20xy/|S|$ of the other
supports. Choose a line that contains at least one third of these
intersections. The family $T$ of all rank-two forms with supports
containing this line has size at least
$$
(7x/16-1-320y/7)/3\ge x/9 .
$$
A plane omitting the line meets at most three of the planes in $T$.
The ordered disjoint-pair bound and $|T|-3\ge x/10$ therefore
give $|S\setminus T|\le100y$. It follows that $|T|\ge31x/128$
and $|T|-3\ge x/5$, which improve the outsider bound to $50y$.
The forms outside $T$ cover at most
$$
50y\frac9{4x}+(xy)\frac6{x^2}
=\frac{237y}{2x}<\frac14
$$
of the $h$-spaces. If the support span of $T$ had dimension at most
$h$, at least one quarter of the $h$-spaces would have annihilators
complementary to an $h$-space containing it. These would all be
uncovered by $T$, a contradiction. Thus $A$ contains an
$h$-dimensional common-factor subspace. The last step uses the
same complement count as the
[hollowing lemma](strict_nonsaturation_star.md).

## Hollowing spaces in codimension three

Let $A$ be $h$-hollowing of dimension $h+j$ in dimension $h+3$,
again with $h-j\ge9$, $x=2^h$ and $y=2^j$. The total number of
$h$-spaces is $(8x-1)(4x-1)(2x-1)/21$. For rank two, split by the
dimension of the image in the symplectic quotient. The image-zero
case contributes $2x-1$. The image-one case chooses one of three
lines, an $(h-1)$-space in the radical, and one of four graph
lifts. Their sum is $(2x-1)(4x-3)$.

For rank four, the image-one case contributes 15, one for each
line. The image-two case chooses a Lagrangian, a hyperplane in
the radical and one of four graph lifts. Their sum is $30x-45$.
For rank six, the radical must be contained and the quotient must
be Lagrangian, giving 135 choices. Larger ranks have no isotropic
$h$-space. For $x\ge512$ the proportions for ranks two, four
and six are at most $21/(8x)$, $10/x^2$ and $45/x^3$,
respectively. In particular $10/x^2$ bounds all ranks above two.

The covering inequality gives $|S|\ge191x/512$. The pair bound
and line selection give
$$
|T|\ge (191x/512-1-(10240/191)y)/3\ge11x/128.
$$
Successive applications of
$(|T|-3)|S\setminus T|\le10xy$ give outsider bounds $130y$,
$90y$, $53y$, and $40y$. Indeed the resulting lower bounds on
$|T|-3$ are respectively $x/13$, $x/9$, $10x/53$, and $x/4$,
using $x\ge512$ and $y/x\le1/512$. The forms outside $T$ then
cover at most $115y/x\le115/512<1/4$ of the $h$-spaces.
The complement argument gives the common-factor subspace.

## Squares into adjacent layers

Suppose the abelianization $L_1$ is elementary abelian. Then all
layers are elementary, because they are additively generated by
iterated brackets of elements of $L_1$. For $u\in L_i$, let
$q_i(u)$ be the square of a lift modulo $\gamma_{i+2}$, viewed
as an element of $L_{i+1}$. This is well-defined. Changing the
lift by an element of $\gamma_{i+1}$ introduces a square in
$\gamma_{i+2}$ and a commutator in $\gamma_{2i+1}\subseteq
\gamma_{i+2}$. The map $q_i$ is linear for $i\ge2$, since
$[\gamma_i,\gamma_i]\subseteq\gamma_{2i}\subseteq\gamma_{i+2}$.

Take a defining weight-two generator with graded value
$y=[u,v]\in L_2$. The commutator identity
$[u^2,v]=[u,v]^u[u,v]$ gives, in $L_3$,
$$
q_2(y)=[q_1(u),v]+[y,u] .
$$
All terms here are in characteristic two. Thus after fixing the
graded bracket and the weight-one squares into $L_2$, the weight-two
squares into $L_3$ are determined. For a defining generator
$z=[w,v]$ of weight $i\ge3$, the same identity gives
$$
q_i(z)=[q_{i-1}(w),v] ,
$$
because the correction $[[w,v],w]$ lies in
$\gamma_{2i-1}\subseteq\gamma_{i+2}$. Hence the graded bracket and
the first-layer squares into $L_2$ determine every higher square
into its adjacent layer.

In the Sims count with elementary layers, all relative orders
are two and each same-layer power word is zero. The additive
graded groups are therefore fixed before choosing the remaining
power words. One may count the graded brackets first, then count
compatible powers, then count the positive-excess commutator
coefficients using the same uniform bound. At a transition
from layer of dimension $a$ to one of dimension $b$, for source
weight at least two, this saves $ab$ bits in the power array.

## Additional square restrictions for a common-factor leading map

Suppose $L_1=\langle a\rangle\oplus X$ with $X$ of dimension $h$,
$Y=L_2$ has basis $y_i=[a,x_i]$ for a basis $(x_i)$ of $X$, and
$[X,X]=0$ in $L_2$. Set $B(z,x)=[z,x]$ for $z\in Y,x\in X$,
and $A(z)=[z,a]$, with both maps valued in $L_3$. Let
$K=\{z\in Y:B(z,X)=0\}$ and $k=\operatorname{codim}_Y K$.

For each $i,j$ the commutator $[x_i,x_j]$ of lifts belongs to
$\gamma_3$. Its square and its commutator with $x_i$ lie in
$\gamma_4$, so $[x_i^2,x_j]$ lies in $\gamma_4$. Thus
$q_1(x_i)\in K$. Identifying $X$ with $Y$ via
$x_i\mapsto y_i$, Jacobi gives $B(y_i,x_j)=B(y_j,x_i)$.
The symmetric bilinear map factors through the quotient by $K$
in both inputs. Its values span at most $\binom{k+1}2$ dimensions.
If $b=\dim L_3$, then $b\le h+\binom{k+1}2$, since the other
bracket values in $L_3$ come from $A(Y)$.

Write $v=q_1(a)$. Then $A(v)=0$, and computing $q_2(y_i)$
using the two orders of its defining commutator gives
$$
A(q_1(x_i))=A(y_i)+B(v,x_i)+B(y_i,x_i).
$$
Once the grade is fixed, there are at most $2^{h-\operatorname{rank} A}$
choices for $v$. At each $v$, every $q_1(x_i)$ has at most
$2^{h-k-\operatorname{rank}(A|_K)}$ possibilities. This saves
$$
\operatorname{rank} A+h(k+\operatorname{rank}(A|_K))
$$
bits from the first-layer square coordinates into $L_2$. A
lower bound computable from the first depth transition is the
minimum of $R+h\max(k,R)$ over $0\le k\le h$ with
$b\le h+\binom{k+1}2$, where $R=\max(0,b-\binom{k+1}2)$.
Indeed $\operatorname{rank} A\ge R$ and
$\operatorname{rank}(A|_K)\ge\operatorname{rank} A-k$.
These positions are all distinct from the higher square positions
counted above.

## Joint leading bracket and defining-pair count

In a transition to an elementary layer of dimension $b$, order the
$N$ selected candidate pairs and choose the defining basis greedily
from their graded commutator values. Their images generate the layer.
The kernel of the resulting surjection from $\mathbb F_2^N$
determines both the greedy basis positions and all leading values
in that basis. There are at most
$\genfrac{[}{]}{0pt}{}{N}{b}_2\le2^{b(N-b)+2}$ possibilities
for the leading values and defining pairs jointly.

At the first transition count only the selected weight-two positions.
When the core-involving brackets in $L_2$ are fixed, homogeneous
Jacobi recovers the omitted weight-three values by induction on the
core-generator index, as in [Li and Qiao, Section 2.3](https://arxiv.org/html/2610.14509v3#S2.SS3). The recovered
core map can be used in their outside-pair count. At the later
transitions all core positions are selected. The same defining
positions remove the positive-excess coefficients already removed
in the fixed-rank depth recursion.
