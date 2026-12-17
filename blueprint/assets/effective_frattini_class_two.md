# An explicit Frattini-class-two counting bound

Let $f_H(p^m)$ count the groups of order $p^m$ with central elementary
abelian Frattini subgroup. For every prime $p$ and every $m\ge1$,

$$
\log_p f_H(p^m)\le Q(m)+10m,\qquad Q(m)=\tfrac2{27}m^3-\tfrac49m^2.
$$

This gives an effective $C_H$ in the class-two component of the upper
bound in Li and Qiao's equation (159). It uses Burnside's lemma and two
estimates for geometric eigenspaces. It leaves the concentration and
finite extension terms in the eventual group-count comparison to be
made effective. [Li and Qiao, equation (159)](https://arxiv.org/html/2610.14509v3#S14.E159) ·
[Bläser, Li, Qiao and Rogovskyy, Section 4](https://arxiv.org/html/2503.07299v1#S4)

## The representation and the Burnside sum

Write $n$ for the dimension of the Frattini quotient $V$, $w$ for the
dimension of the Frattini subgroup $W$, and $m=n+w$. The universal
square or $p$th-power and commutator module $U$ has dimension
$D=n(n+1)/2$ over $\mathbb F_p$. It has an invariant exterior-square
submodule $\Lambda^2V$ and quotient $V$ under the action of
$\mathrm{GL}(V)$. For odd $p$ this is the direct sum representation.
For $p=2$ it is the action on the central square and commutator
symbols. The groups with fixed $n,w$ correspond to the orbits on
surjections $U\to W$, with change of bases acting on both sides. We
can count orbits on all maps for an upper bound.

For $P\in\mathrm{GL}(V)$, $B\in\mathrm{GL}(W)$, let $\nu(P,B)$ be the
codimension of the intertwiners from the induced operator on $U$ to
$B$ on $W$. Burnside's lemma bounds the number of groups for this pair
of dimensions by

$$
\frac {p^{Dw}}{|\mathrm{GL}(n,p)|\,|\mathrm{GL}(w,p)|}
\sum_{P,B}p^{-\nu(P,B)}.
$$

An operator on $U$ whose largest geometric eigenspace has dimension
$D-e$ over the algebraic closure has $\nu(P,B)\ge we$ for every $B$.
In Jordan form each block of $B$ of length $b$ can intertwine with at
most $D-e$ matching blocks on $U$, contributing at most $b$ per block.
The sum of the lengths of the blocks of $B$ is $w$.

## Deficits on the exterior square

Let $r$ be the largest geometric eigenspace dimension of $P$, and put
$k=n-r$. On a tensor product of two Jordan blocks of lengths $a,b$,
an eigenspace has dimension at most $\min(a,b)$ and is zero unless
the eigenvalues multiply to its eigenvalue. This follows by identifying
the kernel equation with an intertwiner between two single Jordan
blocks. The inverse transpose of a single invertible Jordan block
remains a single block of the same length.

On $V\otimes V$, for each block of length $b$ at the second coordinate
there are at most $r$ matching blocks at the first coordinate. This
bounds each geometric eigenspace on $V\otimes V$ by $nr$. The sum of
its diagonal block contributions is at most $n$. On $\Lambda^2 V$,
the two off-diagonal block summands become one and each exterior
square of a single block injects into its tensor square by
$x\wedge y\mapsto x\otimes y-y\otimes x$, including in characteristic
two. Thus each geometric eigenspace on $\Lambda^2 V$ has dimension
at most $(nr+n)/2$. The quotient $V$ adds at most $r$. It follows that

$$
e\ge nk/2-r=n(k/2-1)+k.
$$

If $P$ is nonscalar and has an eigenspace $H$ of dimension $r$ for
$\lambda$, choose $x$ with $(P-\lambda I)x\ne0$. On the vectors
$x\wedge h$ for $h\in H$, the operator $\Lambda^2 P-\lambda^2 I$
has image $\lambda(P-\lambda I)x\wedge H$ of dimension at least
$r-1$. For every eigenvalue other than $\lambda^2$ the same rank
bound follows from $\Lambda^2H$, which has dimension $\binom r2$.
In the use below $r\ge11$. This gives the alternative deficit
$e\ge r-1=n-k-1$ on $U$.

## A uniform sum in the balanced range

Assume $n\ge14$ and $1/4\le t=w/n\le3/4$.

- If $k\ge11$, then $we\ge(9/2)nw\ge n^2+w^2$. The total contribution
  is at most one, by bounding the number of pairs by $p^{n^2+w^2}$.
- If $1\le k\le10$ and a largest eigenspace has eigenvalue in
  $\mathbb F_p$, there are at most $(p-1)p^{2nk}$ choices of $P$ for
  this $k$. For each eigenvalue write $P-\lambda I$ as a product of
  an $n$-by-$k$ matrix and a $k$-by-$n$ matrix. For $k\le3$, the
  bound $e\ge n-k-1$ gives
  $2nk+w^2-we\le9n-3n^2/16<7n$. For $4\le k\le10$, the general
  bound gives $2nk+w^2-we\le n(2k+(5/16-k/8)n)<7n$. In this last
  estimate the function $t^2-(k/2-1)t$ is convex and its larger
  endpoint value is at $t=1/4$. The exponent per $n$ is largest
  at $n=14$ and $k=10$, where it is $55/8$.
- If $1\le k\le10$ and no largest eigenspace has eigenvalue in
  $\mathbb F_p$, then $r\le n/2$ by Frobenius conjugacy. Thus
  $14\le n\le20$ and $k\ge n/2$. Even counting all pairs gives
  exponent at most $n^2+w^2-we\le n^2(21-n)/16<7n$. The bound
  follows from the same maximization over $t$, using $k\ge7$.
- If $P=\lambda I$, the restrictions of an intertwiner to
  $\Lambda^2 V$ have image in the $\lambda^2$ eigenspace of $B$.
  Thus $\nu(P,B)\ge\binom n2\operatorname{rank}(B-\lambda^2 I)$.
  There are at most $p^{2wa}$ choices of $B$ of rank difference $a$.
  Since $\binom n2\ge2w$, the sum over $B$ is at most $w+1$. Sum
  over the $p-1$ scalars.

Together these give $\sum_{P,B}p^{-\nu(P,B)}\le p^{7n+5}$. The two
general linear groups in the denominator have total order at least
$p^{n^2+w^2-4}$. Indeed $\prod_{i\ge1}(1-p^{-i})\ge9/32>1/4$,
by keeping the first two factors and bounding the tail by one minus
the sum of its omissions.

Write $E=Dw-n^2-w^2$. With $z=n-2w$, direct expansion gives

$$
E-Q(m)=-\frac{z^2+5z}{18}m-\frac{z^3}{54}-\frac{5z^2}{18}.
$$

This is nonpositive for $z\ge0$. Otherwise use $-z\le2m$ to bound
it by $m(-z^2/54-5z/18)\le25m/24$. The exponent for a pair of
dimensions in the balanced range with $n\ge14$ is at most
$Q(m)+25m/24+7n+9$. Adding $\log_p(m+1)$ to cover all profiles
still gives $Q(m)+10m$, since $n\le4m/5$ and $m\ge18$.

## The unbalanced and small profiles

Ignoring changes of basis on $V$, a group is determined by a
codimension-$w$ subspace of $U$. Counting surjections and dividing
by $|\mathrm{GL}(w,p)|$ bounds the count by $p^{Dw-w^2+2}$. Put
$v=w/m$. The exponent before the last constant is

$$
Dw-w^2=\tfrac12(1-v)^2v\,m^3+(v/2-3v^2/2)m^2.
$$

For $t<1/4$, we have $v<1/5$. The difference between the leading
coefficient of $Q(m)$ and that cubic coefficient is at least
$34/3375$. The quadratic difference $4/9+v/2-3v^2/2$ is at most
$35/72$. For $t>3/4$, we have $v>3/7$, the cubic deficit is at
least $38/9261$, and the quadratic difference is at most $169/441$.
For a cubic deficit $a$ and a quadratic excess $b$, completing the
square gives $-am^3+bm^2\le b^2m/(4a)$. The two resulting linear
constants are less than six and nine, respectively. Adding the
constant two and $\log_p(m+1)$ stays below $10m$ for $m\ge6$.

For the balanced profiles with $n\le13$, the crude upper bound
with $\lceil\log_2(m+1)\rceil$ added has excess over $Q(m)$ at
most $10m$. The adjacent rational computation checks all 48 profiles
and all profiles for $m\le5$. The profile $w=0$ consists of the
elementary abelian group alone and satisfies the same per-profile
upper bound. Thus summing over the at most $m+1$ profiles proves
the stated inequality.
