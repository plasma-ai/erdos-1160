# Neither-normal Sylow bounds with a three-dimensional first derived layer

The [exact computation](s3_rank_three.py) bounds the number of groups of order
$3\cdot2^{m-2}$ with neither Sylow subgroup normal. It uses the existing
$S_3$ chief-factor recurrence with the corank-one base and the rank-two
class-three profile restriction. The upper bound is below one hundred
twenty-eighth of the Higman lower bound on $g(2^m)$ for $21\le m\le25$.
At $m=26$ the calculated upper bound exceeds that lower bound.

| $m$ | Kernel exponent $n=m-3$ | Base-two logarithm of upper bound |
| --- | --- | --- |
| 21 | 18 | 482.253212 |
| 22 | 19 | 567.748075 |
| 23 | 20 | 666.688179 |
| 24 | 21 | 770.282723 |
| 25 | 22 | 882.730873 |
| 26 | 23 | 1014.593913 |

Run from the directory containing this file with
[`python3 -B s3_rank_three.py`](s3_rank_three.py).
The comparisons use integers. The logarithms are for display.

## Cohomology and support

Let $Q$ be an intermediate 2-group of class $c\ge3$ with elementary
abelian abelianization of dimension $d$, and let $k=\log_2|Q'|$.
Write $L_i=\gamma_i(Q)/\gamma_{i+1}(Q)$, $v=\dim L_2$,
$D=\binom{d+1}{2}$ and $W=(Q/Z(Q))^{ab}$ of dimension $\delta$. All
the $L_i$ are elementary abelian by generation of the graded Lie ring
in degree one. The bracket $B\colon\Lambda^2 W\to L_2$ is onto. Each
$b\in L_2^*$ gives an alternating form on $W$. The support of such a
form is the span of its contractions in $W^*$. Let $U$ be the common
radical of the forms and let $\epsilon=\dim W/U$.

The Ellis–Wiegold maps $\Psi_i$ have values in $L_i\otimes W$. The
multiplier inequality and universal coefficients give

$$\dim H^2(Q,\mathbb F_2)\le D+k(\delta-1)-\sum_{i=2}^c\dim\operatorname{im}\Psi_i.$$

Lifts of $U$ centralize the graded Lie algebra by Jacobi. Placing
$u\in U$ last in $\Psi_i$ leaves only the tensor of a simple commutator
with $u$. Thus the image contains $L_i\otimes U$. After projection
modulo this tensor subspace, let $r$ be a lower bound for the rank of
$\Psi_2$. For $i\ge3$ the projected rank is at least
$\max(0,\epsilon-i)$. To see this, choose a nonzero weight-$i$ simple
commutator on lifts of basis elements of $W/U$. Such lifts generate the
graded layers of degree at least two. Place each unused basis element
last in turn. Only the term with that element in the second tensor
factor survives projection onto its coordinate. It has the same
nonzero first factor in each case. This gives

$$\dim H^2(Q,\mathbb F_2)\le D+k(\epsilon-1)-r-\sum_{i=3}^c\max(0,\epsilon-i).$$

The dual of the projected $\Psi_2$ sends a tensor with coordinates
$x_i$ in $(W/U)^*$ to $\sum_i x_i\wedge b_i$ for a basis of forms
$b_i$. Its kernel also describes the kernel of the original dual map.
Indeed, components outside the joint support vanish by independence of
the $b_i$. By Jacobi, the transpose of $L_2\otimes W\to L_3$ has image
in this kernel. In particular its dimension bounds $\dim L_3$.
[Rai, Proposition 2.1 and the proof of Theorem 1.1](https://arxiv.org/html/2301.09101)

## Rank-two refinement

For $v=2$, an independent kernel pair $(x,y)$ forces
$b_1=x\wedge p+y\wedge q+\alpha x\wedge y$ and
$b_2=x\wedge q+y\wedge s+\beta x\wedge y$ by comparing exterior
coefficients. Consequently $\epsilon\le5$. If $\epsilon=5$, these five
support vectors form a basis. Absorb the pure $x\wedge y$ terms by
changing $p,s$. Comparing coefficients in the resulting two-form model
shows that every kernel pair is a multiple of $(x,y)$. For example,
writing another pair in the basis $x,y,p,q,s$, the coefficients of
$x\wedge y\wedge p$, $y\wedge p\wedge q$, $x\wedge p\wedge s$,
$x\wedge y\wedge s$, $y\wedge p\wedge s$ and $x\wedge q\wedge s$
successively kill all but the coefficients of $x$ and $q$ in the first
vector and of $y$ and $q$ in the second. The remaining coefficients
force the two $q$ coefficients to vanish and the $x,y$ coefficients
to agree. All three nonzero pencil forms in this model have rank four.

For $\epsilon=4$, some form in the pencil has rank four. Otherwise two
basis forms have rank two with disjoint supports and their sum has rank
four. Wedge with a rank-four form is an isomorphism between exterior
degrees one and three in dimension four. At $\epsilon=3$, the Jacobi map
has rank one since its third exterior power has dimension one and the
forms are nonzero. These cases give the triples
$(\epsilon,r,\max\dim L_3)=(3,1,5),(4,4,4),(5,9,1)$.

For $\epsilon\ge5$, if every relation has dependent coordinates and
$L_3\ne0$, exactly one nonzero pencil form $b$ has rank two. A dependent
relation requires such a form, and two rank-two forms have joint support
at most four. Its kernel tensors are contained in
$b\otimes\operatorname{supp} b$. The higher tensor argument from the
[rank-two proof](s3_kernel_262144.md) gives the exponent $D+k-2$.
In addition, $\dim L_3\le1$. Choose $x,y$ whose images span the quotient
of $W$ by the radical of $b$, and put $t=B(x,y)$. The annihilator of the
functional $b$ on $L_2$ is graded central. Write $u,v\in\mathbb F_2$ for
the coefficients of $t$ in $x^2,y^2$ modulo this annihilator and $\gamma_3$.
Put $r_1=[t,x]$, $r_2=[t,y]$, and $s=t^2$ in $L_3$, where $t$ is lifted
to $\gamma_2$. The relations $[x^2,x]=[y^2,y]=1$ give $ur_1=vr_2=0$.
Expanding $[x^2,y]$ and $[y^2,x]$ modulo $\gamma_4$ gives
$ur_2=s+r_1$ and $vr_1=s+r_2$. For each $(u,v)$, these force $r_1,r_2$
to span at most one dimension. They generate $L_3$ because the radical
of $b$ acts trivially on $L_2$. In class three the computation uses the
resulting restrictions on $k-2=\dim L_3$.

## Rank-three refinement

For $v=3$ and $\epsilon\le7$, use the graph bound
$r\ge\max(1,3\epsilon-9)$ in the projected inequality. The three-edge
case of the graph bound gives $3\epsilon-9$ for $\epsilon\ge4$.
[Kalithasan, Mavely and Thomas, Propositions 2.7 and 2.8](https://arxiv.org/html/2309.02793v6)

For $\epsilon\ge8$, a dual Jacobi relation of tensor rank $t$ can be
expressed as $\sum_{i=1}^t x_i\wedge b_i=0$ with both sets independent.
Comparing components outside $X=\langle x_i\rangle$ gives
$b_i=\sum_j x_j\wedge p_{ij}+\beta_i$, where $p_{ij}=p_{ji}$ and
$\beta_i\in\Lambda^2X$. The $t$ forms have joint support at most
$t(t+3)/2$, which equals $2,5,9$ at ranks $1,2,3$.

First suppose every relation has tensor rank at most two. Two distinct
two-dimensional planes of forms arising from rank-two relations would
have union support at most six. If each has support at most four, they
share a nonzero form of rank at least two. If one has support five, the
rank-two normal form gives rank four for the shared form. Thus when
$\epsilon\ge8$ all rank-two relations use the same plane. A rank-one
relation outside that plane would force $\epsilon\le5+2=7$. If there
are only rank-one relations, their active forms span at most two
dimensions, since any three independent rank-two forms have joint
support at most six. In all cases the forms used in the kernel span a
subspace $A\subset L_2^*$ of dimension at most two and joint support
dimension $s\le5$. The dual Jacobi kernel is contained in $A$ tensored
with this support and has dimension at most five by the rank-two
calculation.

Let $K\subset W$ annihilate the joint support of $A$. Then
$[L_2,K]=[A^\perp,L_1]=0$ in the graded Lie algebra. For $z\in K$ we
have $B(z,W)\subset A^\perp$, which is graded central. Jacobi gives
$[z,L_i]=0$ for every $i\ge2$. Thus any iterated bracket of weight at
least three with an argument in $K$ vanishes. Placing that argument
last shows $L_i\otimes K\subset\operatorname{im}\Psi_i$ for $i\ge3$.
The original $\Psi_2$ has rank at least $3\delta-5$. The bound for
$H^2$ is therefore at most

$$D+k(\delta-1)-(3\delta-5)-(k-3)(\delta-s)\le D+4k-10.$$

It remains to bound the case of a rank-three relation, where
$\epsilon\in\{8,9\}$. Let $X=\langle x_1,x_2,x_3\rangle$ come from that
relation. Modulo $X$, the six symmetric $p_{ij}$ span a space of
dimension $\epsilon-3$ identified with $\operatorname{Sym}^2 X$ or its
quotient by a nonzero quadratic $q$. In either case the original
Jacobi relation spans the dual kernel, as follows.

For any other relation with coordinates $y_i$, let $u_i$ denote the
images of $y_i$ modulo $X$. Its coefficients with one factor in $X$
give $\sum_i (x_it)\wedge u_i=0$ for every $t\in X$. In the quotient
case, if $t$ does not divide $q$, the three $x_it$ are independent modulo
$q$. Projecting the wedge equation onto the cross terms with the
complement of their span gives $u_i\in tX$ modulo $q$. A nonzero
$u_i$ could meet this condition for at most four nonzero $t$, since each
of its two representatives has at most two distinct linear factors.
At least five of the seven nonzero $t$ do not divide $q$. Hence all
$u_i=0$. In dimension nine, each representative must be divisible by
all seven nonzero $t$, and the same conclusion follows.

Now $y_i\in X$. Define $Yx_i=y_i$ and compare the coefficients with
two factors in $X$. In the quotient case these give
$t\wedge Yt=q(t)w$ for all $t$, for some $w\in\Lambda^2X$, with $q(t)$
the evaluation of the polynomial in the coefficients of $t$ in the
given basis. In dimension nine the same equation has right side zero.
If $w\ne0$, its support is a plane. Each of the four vectors outside
that plane must satisfy $t\wedge Yt=0$. Any three are independent and
sum to the fourth, so all four eigenvalues agree. Therefore $Y$ is
scalar. If the right side is identically zero, every line is
$Y$-invariant, which also makes $Y$ scalar. This proves the kernel claim.

Because $c\ge3$, the one-dimensional kernel gives $\dim L_3=1$. Choose
a generator $a_3$ of $L_3$, and identify $L_2$ with coordinate vectors
from the basis dual to the $b_i$. Then $[a,u]=(a\cdot x(u))a_3$ for
$a\in L_2$, where $x(u)$ is the vector of the $x_i(u)$. Put
$\lambda(u)=[a_3,u]\in L_4$. For $z$ in the annihilator of $X$ in
$L_1$, the bracket $B(u,z)$ equals $Z(z)x(u)$ for a symmetric matrix
$Z(z)$ with entries $p_{ij}(z)$. These matrices span a space of
dimension $\epsilon-3\ge5$. Jacobi gives
$[a,Z(z)x]=(a\cdot x)\lambda(z)$ since $[a,z]=0$. Put $a=Z(z)x$ to
obtain $(x^\mathsf{T}Z(z)x)\lambda(z)=0$. The matrices with nonzero
diagonal span the matrix space, since the zero-diagonal subspace of
all symmetric matrices has dimension three. If $Z(z)=0$, the same
conclusion for $\lambda(z)$ follows by adding and subtracting a lift
with nonzero diagonal. Hence $\lambda$ vanishes on the annihilator
of $X$.

The images of the $Z(z)$ span $L_2$, since otherwise every matrix in the
space would kill a common nonzero vector. The subspace of symmetric
$3\times3$ matrices that kill a fixed nonzero vector has dimension
three, as the evaluation map at that vector has rank three. Thus
$[L_2,L_2]=0$ by the same Jacobi identity. Applying it with two vectors
whose $x$-images are independent gives
$0=(a\cdot x(u))\lambda(v)+(a\cdot x(v))\lambda(u)$. Choosing $a$
to isolate either coefficient proves $\lambda=0$, hence $L_4=0$.
The rank-three relation case thus has $c=3$ and $k=4$. The projected
bound with $r=3\epsilon-1$ gives $\dim H^2(Q,\mathbb F_2)\le D$,
which also satisfies the bound $D+4k-10$ used in the computation.
