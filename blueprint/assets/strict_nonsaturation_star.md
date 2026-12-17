# A common-factor subspace in a binary hollowing space

Let $X$ have dimension $d$ over $\mathbb F_2$, and let
$A\le\bigwedge^2 X^*$ be $h$-hollowing of dimension $M=h+j$.
If $d\ge h+1$ and $h-j\ge10$, then $A$ contains a subspace
of dimension $h$ with a common exterior factor.

Put $x=2^h$ and $y=2^j$, so $y/x\le1/1024$. A rank-two form
has at most $3/x$ of the $h$-spaces isotropic. Each form of higher
rank has at most $24/x^2$ of them isotropic. These are the Lagrangian
bound and its saturated alternative used in the
[low-rank comparison](low_rank_strict_nonsaturation.md#a-fixed-width-map-bound). The $h$-hollowing
condition therefore gives at least $5x/16$ rank-two forms in $A$.
Write $S$ for the set of these forms. Each such form is decomposable
and determines a unique two-dimensional support in $X^*$.

Two distinct forms from $S$ sum to rank four exactly when their support
planes are disjoint. For a fixed rank-four sum, the two planes must be
complementary nondegenerate planes for the inverse symplectic form on
its four-dimensional support. There are twenty nondegenerate planes.
Indeed each has six ordered pairs with symplectic pairing one, and the
whole space has $15\cdot8$ such pairs. Thus at most $20xy$ ordered
pairs in $S^2$ have disjoint supports.

For $a\in S$, count the forms $b\in S$ with $a+b\in S$. The average
of this count is at least $|S|-1-20xy/|S|\ge |S|-1-64y$. Choose $a$
attaining that bound. The support of each counted $b$ contains one of
the three lines in the support of $a$. Hence some line $L$ lies in the
supports of a set $T\subseteq S$ with

$$|T|\ge (5x/16-1-64y)/3\ge 85x/1024.$$

Take $T$ to include all members of $S$ with this property. A plane
omitting $L$ meets at most three planes containing $L$. Therefore
there are at least $2(|T|-3)|S\setminus T|$ ordered disjoint pairs.
Since $|T|-3\ge x/13$, the outsider count is at most $130y$. In
turn $|T|\ge |S|-130y\ge190x/1024$, so $|T|-3\ge x/6$ and
the outsider count is at most $60y$. All forms outside $T$ together
cover at most $(24+3\cdot60)y/x<1/4$ of the Grassmannian.

The supports of $T$ lie in the span of $L$ and the companion covectors
of the common-factor subspace $A\cap(L\wedge X^*)$. If that span
has dimension at most $h$, enlarge it to an $h$-space. At least one
quarter of the $(d-h)$-spaces are complements to that space, because
there are $2^{h(d-h)}$ complements and at most $4\cdot2^{h(d-h)}$
such subspaces in total. A decomposable form is isotropic on an
$h$-space exactly when its support meets the annihilator of that
$h$-space nontrivially. Hence at least one quarter of the $h$-spaces
would be uncovered by $T$, a contradiction. This proves the claim.

## Consequences for the group count

To count dual spaces without choosing a basis adapted to the common
factor, specify the line, the $h$-space modulo the line, and a completion
of the resulting $h$-dimensional subspace of $A$. Gaussian bounds give
the exponent

$$d+h(d-1-h)+(M-h)\left(\binom d2-M\right)+4.$$

The group count can choose adapted coordinates. On any minimal Sims
core image $U$ of dimension $h+1$, restriction of $A$ is injective
because the commutator map on $U$ surjects onto the whole target.
Choose a factor $\alpha$ spanning $L$ and $h$ companion covectors
$\beta_1,\ldots,\beta_h$. Their restrictions form a basis of $U^*$,
since injectivity makes the restrictions of the $h$ wedges independent.
Choose the dual basis $a,x_1,\ldots,x_h$ in $U$, and extend it to the
whole first layer by vectors killed by all $h+1$ covectors. The
specified common-factor subspace is now fixed in coordinates.
Only the completion remains, with exponent
$(M-h)(\binom d2-M)+2$ when $M>h$ and zero when $M=h$.
