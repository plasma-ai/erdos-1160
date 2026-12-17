# Class-three kernels with wide third layer

The [integer computation](class_three_rank_action_m26.py) bounds class-three
2-groups $P$ with elementary abelianization of rank $d$, derived
subgroup $E=P'$ of order $2^k$, and $P'/\gamma_3(P)$ of rank $f$.
Assume the third layer $B=\gamma_3(P)$ has rank $b=k-f\ge3$.

## Rank of the action differences

The class-three condition makes $E$ abelian. The elementary
abelianization makes both $E/B$ and $B$ elementary abelian, by the
multilinearity of the corresponding commutators. Hence $E$ has
exponent at most four and $2E\le B\le E[2]$. For each possible rank
$a$ of $2E$, there is one type $C_4^a\times C_2^{k-2a}$ for $E$.
There is one orbit of $B$ of dimension $b$ for fixed $a$, since
$B/2E$ is a subspace of $E[2]/2E$ and the elementary direct
summands of $E$ allow all linear transformations of this quotient.

Every action difference $M_z$ vanishes on $B$ and takes values in $B$,
so it defines a linear map from $E/B$ to $B$. Products of action
differences vanish, so the image $U$ of $P/P'$ as differences is a
linear subspace of $\operatorname{Hom}(E/B,B)$. The images of the maps
in $U$ span $B=[E,P]$.

Suppose each nonzero map in $U$ has rank one. Then all maps share an
image line or a common nonzero functional on $E/B$. To see this,
two rank-one maps with different image lines must have the same
functional for their sum to have rank one. Any other rank-one map
has image line different from at least one of those two maps, so it
has the same functional. A common image line would give $b\le1$.
For a common functional $\ell$, write
$M_z=u\mapsto\ell(u)\rho(z)$ with $\rho:P/P'\to B$ linear and
surjective. Since commutators generate $E/B$, their composition with
$\ell$ is a nonzero alternating 2-form $\beta$ on $P/P'$.
Jacobi gives $(\lambda\circ\rho)\wedge\beta=0$ for all
$\lambda\in B^*$. The kernel of $x\mapsto x\wedge\beta$ in the
dual of $P/P'$ has dimension at most two. Indeed, any nonzero $x$
in the kernel implies $\beta=x\wedge y$ for some $y$, and the
kernel is then the span of $x,y$. As $b\ge3$, the independent
forms supplied by $B^*$ contradict this bound. Thus some action
difference has rank at least two.

## Counting action images with a maximal-rank pivot

For a fixed maximal rank $r$, fix a rank-$r$ map $J$ that occurs as
the first basis element of $U$. Every map $M\in U$ has both
$\operatorname{rank} M\le r$ and $\operatorname{rank}(M+J)\le r$.
Choose $r$-spaces $X,Y\le B$ containing their respective images.
Let $t=\dim(X\cap Y)$. The sum $X+Y$ contains the image of $J$.
Choose the sum, then $X$, then $X\cap Y$ in

$$
{b-r\brack r-t}_2{2r-t\brack r}_2{r\brack t}_2
$$

ways. The choices of complement $Y/(X\cap Y)$ to $X/(X\cap Y)$
in the quotient of $X+Y$ number $2^{(r-t)^2}$. For each basis
vector $v\in E/B$, the possible values of $M(v)$ lie in the
intersection of $X$ with the translate $J(v)+Y$. There are at most
$2^t$ choices per vector. Sum the resulting product, including
$2^{ft}$, over $t$. This bounds the number of admissible candidates
for every subsequent basis element of $U$.

For a given $s$-space $U$ containing rank-$r$ maps, some $r$ by $r$
minor is a nonzero Boolean polynomial on $U$ of degree at most $r$.
It has at least $2^{\max(0,s-r)}$ nonzero values. For this bound,
multilinearize the polynomial and take a monomial of maximal degree.
Fixing the other variables preserves its coefficient, so each such
restriction has at least one nonzero value. Hence each eligible
action image occurs in the ordered-basis count at least
$2^{\max(0,s-r)}|\operatorname{GL}(s,2)|/(2^s-1)$ times. The
computation divides by this multiplicity, taking the minimum with the
unrestricted basis count of matrices of rank at most $r$.

## Extension classes

For each image $U$, the surjections onto $U$ from the elementary
abelianization are equivalent under changes of its basis. Choose
an element of the quotient whose difference $M$ has rank $r$.
Its fixed subgroup in $E$ has order $2^{k-r}$. Its norm map is
$N=2+M$, which factors as a linear map from $E/B$ to $B$ and
has rank at least $|a-r|$. Since $MN=NM=0$, the positive cyclic
cohomology groups have order $|E|/(|\operatorname{im} M|
|\operatorname{im} N|)$, at most $2^{k-r-|a-r|}$. The usual
cyclic splitting count from [`rank_ten_524288.md`](rank_ten_524288.md) bounds extensions
for this action by

$$
2^{(k-r)\binom d2+d(k-r-|a-r|)}.
$$

The computation sums this bound over $a\le\min(f,b)$ and the possible
maximal ranks $r\ge2$.
