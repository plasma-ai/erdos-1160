# Class-three rank-two action images with a common kernel

Let $P$ have elementary abelianization $V=P/P'$ of rank $d$,
class three, and derived subgroup $E=P'$ of order $2^{10}$. Let
$B=\gamma_3(P)$ and $F=E/B$ both have rank five. The action
differences form a subspace $U\subseteq\operatorname{Hom}(F,B)$
whose matrix images span $B$. Assume the maximum rank in $U$ is
two. The [integer computation](rank_two_common_kernel_m30.py) bounds
this part of the $(k,c,f)=(10,3,5)$ seed.

Fix a rank-two difference $J\in U$ and project the action to
$B/\operatorname{im}J$, which has dimension three. The images still
span the target. If the projected differences had maximum rank
one, their image span would rule out a common image line, so they
would share a common functional $\ell$ on $F$. Then the projected
action would have the form $u\mapsto\ell(u)\rho(z)$ at $z\in V$,
with $\rho$ surjective. For the bracket $\beta:\Lambda^2V\to F$,
Jacobi would force each element of the three-space $\rho^*((B/\operatorname{im}J)^*)$
to wedge to zero with $\ell\circ\beta$. This contradicts the
two-dimensional upper bound on the wedge kernel of a nonzero
alternating form. Thus there is a rank-two difference $Q$ whose
projection still has rank two. The images of $J$ and $Q$ are disjoint.
The kernel of $J+Q$ is then $\ker J\cap\ker Q$. Since $J+Q$ has rank
at most two, both maps have a common kernel $K$ of codimension two.

For any $M\in U$, let $S=M(K)$ and choose two basis vectors of $F/K$
with lifts in $F$. Denote their images under $J$ and $Q$ by $j_1,j_2$
and $q_1,q_2$, respectively. All four maps $M,M+J,M+Q,M+J+Q$ have
rank at most two and map $K$ onto $S$. If $\dim S=2$, their full
images are contained in $S$. Subtracting then puts the four
independent vectors $j_1,j_2,q_1,q_2$ in $S$, a contradiction.
If $\dim S=1$, the two columns on the chosen lifts have wedge zero
modulo $S$ for each of the four maps. Summing these four equations
gives $j_1\wedge q_2+q_1\wedge j_2=0$ modulo $S$. This bivector has
contraction rank four, while every element of the kernel $S\wedge B$
has rank at most two. This too is impossible, so $S=0$.

It follows that all of $U$ factors through $F/K$. Write the two
commutator forms on $V$ given by a basis of $(F/K)^*$ as $b_1,b_2$.
They are independent since $\beta$ is onto. Let $R\subseteq V^*$
be their joint support. Each $
\lambda\in B^*$ gives a Jacobi pair $(x_1,x_2)$ with
$x_1\wedge b_1+x_2\wedge b_2=0$, by composing the two columns of
the action at $z\in V$ with $\lambda$. This map from $B^*$ is
injective because the action images span $B$. Components of
$x_1,x_2$ outside $R$ vanish by the independence of $b_1,b_2$.
The earlier rank-two pencil calculation gives Jacobi kernel
dimension at most four if $\dim R\ge4$. Hence $\dim R=3$.
All coordinate functionals of the action map on $V$ lie in $R$,
so $\dim U\le3$. At least three basis maps are needed to span $B$
with images of dimension at most two, giving $\dim U=3$.
[Rank-two pencil calculation](s3_rank_three.md)

Normalize a rank-two pivot $J$ using the previous orbit and norm
counts. Now $K$ is fixed by $J$, and $U$ is a three-space in the
ten-dimensional space $\operatorname{Hom}(F/K,B)$ containing $J$.
There are ${9\brack 2}_2$ possibilities. Multiply by the earlier
extension count for each doubling-map representative. [Normalized action count](normalized_class_three_m29.md)

## Exclusion by the square map

In fact a class-three kernel with elementary abelianization and
$\dim\gamma_3(P)\ge5$ has an action difference of rank at least
three. The common-image and common-functional argument above
already excludes maximal rank one. If maximal rank is two, the
common-kernel proof works for every $\dim B\ge5$, since the projected
target $B/\operatorname{im}J$ still has dimension at least three.
The two resulting commutator forms have dual Jacobi kernel of
dimension at most five, so injectivity from $B^*$ rules out
$\dim B>5$.

When $\dim B=5$, the support has dimension three. Each nonzero
alternating form with that support is decomposable, and the
two-dimensional supports of the independent forms meet in one
line. Choose a basis $x,y,z$ so that $b_1=x\wedge y$ and
$b_2=x\wedge z$. The Jacobi pairs are exactly

$$
(a x+b y+c z,\ d x+c y+e z),\qquad a,b,c,d,e\in\mathbb F_2.
$$

The map from $B^*$ onto this five-space is an isomorphism. For
any $v\in V$ with $(x(v),y(v),z(v))\ne0$, evaluation of these
pairs at $v$ surjects onto $\mathbb F_2^2$. If $x(v)=1$, the
free coefficients $a,d$ give surjectivity. Otherwise at least
one of $y(v),z(v)$ is one, and the coefficients $b,c,e$ do.
This evaluation is the dual of the action difference on $F/K$
at $v$. Hence this action difference has rank two and its kernel
on $F$ is $K$.

The square of a lift of $v$ gives a well-defined element $s(v)$ in
$F=E/B$, since $E/B$ is central elementary in $P/B$. In that
class-two quotient the square identity gives
$s(v+w)=s(v)+s(w)+\beta(v,w)$. The lift commutes with its square,
so the action difference at $v$ kills $s(v)$. Choose vectors $v,w$
with active coordinates $(1,0,0)$ and $(0,1,0)$, respectively.
Then the square values at $v,w,v+w$ all belong to $K$, while
$\beta(v,w)$ maps to $(1,0)$ in $F/K$. This contradiction excludes
the maximal-rank-two branch. The integer computation also certifies the
separate conservative count above.
