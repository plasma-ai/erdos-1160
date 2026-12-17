# Class-three seeds with two commutator layers of rank five

Let $P$ be a class-three 2-group with elementary abelianization of
rank $d$ and derived subgroup $E=P'$ of order $2^{10}$. The third
layer $B=\gamma_3(P)$ and $F=E/B$ each have rank five. As in the
[earlier class-three count](class_three_rank_action_m26.md),
the action differences form a linear space
$U\subseteq\operatorname{Hom}(F,B)$ and their images span $B$.
Doubling is a linear map $D:F\to B$ of rank $a$.

## Choosing a rank-two action difference

The earlier Jacobi argument rules out maximal rank one. For
maximal rank two we can choose a rank-two difference $M$ whose
norm $D+M$ has rank at least two if $a\le3$, or three if $a\ge4$.

If $a\le2$, project the action space to
$\operatorname{Hom}(F,B/\operatorname{im}D)$. The projected maps'
images span the target of dimension at least three. If all
nonzero projected maps had rank one, they would share an image
line or a common functional. Their image span rules out a common
line. A common functional $\ell$ gives
$\overline M_z(f)=\ell(f)\rho(z)$ with a surjective linear map
$\rho:P/P'\to B/\operatorname{im}D$. Composing the commutator
pairing with $\ell$ gives a nonzero alternating form $b$.
Jacobi forces $(\lambda\circ\rho)\wedge b=0$ for every dual
vector $\lambda$ of the target. The kernel of wedge with a
nonzero alternating 2-form has dimension at most two, a
contradiction. Thus some $M$ projects to rank two and its
norm also has rank at least two.

If $a=3$ or $4$, some rank-two $M$ has image outside
$\operatorname{im}D$. Otherwise a rank-one action difference $R$
has image outside $\operatorname{im}D$, since the action images
span $B$. Add $R$ to any rank-two difference. This sum still has
rank at least two by projection modulo $\operatorname{im}R$,
and its image is outside $\operatorname{im}D$, a contradiction.
For the chosen $M$, equality in
$\operatorname{rank}D\le\operatorname{rank}M+\operatorname{rank}(D+M)$
would make the two summand images span $\operatorname{im}D$.
Thus the norm rank is at least $a-1$. If $a=5$, the triangle
inequality alone gives norm rank at least three.

## Exact orbit and action-space counts

Normalize the chosen $M$ to $J=\operatorname{diag}(I_2,0)$ and
count the orbits of $D$ under the stabilizer of $J$, as in the
[rank-two pivot count](rank_two_pivot_seed_m28.md).
The row reductions and column generators now act on five rows
and five columns. Keep the allowed pairs of doubling and norm
ranks. Each abelian extension of $F$ by $B$ is determined by its
doubling map, so a choice of representative for the pivot and
doubling suffices.

Every other basis element $A$ of the normalized action space
satisfies $\operatorname{rank}A\le2$ and
$\operatorname{rank}(A+J)\le2$. For fixed $J$, enumerate the zero
map and maps onto a line or plane by choosing their images and
listing spanning column tuples. Exactly 7,912 maps satisfy both
conditions. At each dimension $s\ge3$, count ordered completions
of $J$, excluding the $2^i$ elements of each previous span.
Divide by $|\operatorname{GL}(s,2)|/(2^s-1)$, the number of
completions of $J$ in a fixed space. Here $s\ge3$ because the
basis maps of rank at most two have images spanning a five-space.

For norm rank $h$, the action fixes a subgroup of order $2^8$
and the positive cyclic cohomology orders are at most $2^{8-h}$.
The cyclic splitting bound gives $2^{8\binom d2+d(8-h)}$ extension
classes per action. For maximal action rank at least three, use
the earlier rectangular action count. The
[integer computation](normalized_class_three_m29.py) sums these bounds.
