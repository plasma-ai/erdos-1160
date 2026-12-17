# Class-four seed with first commutator rank five

Let $P$ have class four, elementary abelianization of rank $d$, and
$E=P'=\Phi(P)$ of order $2^{10}$. Assume $P'/\gamma_3(P)$ has rank
five. The [integer computation](class_four_first_five_m30.py) bounds the number
of these seeds below $2^{747}$ when $d=13$.

## Maximal rank two with elementary or cyclic-four Frattini subgroup

Use the [normalized pair](normal_rank_actions_m27.md) for either
elementary $E$ or $E=C_4\times C_2^8$. In binary coordinates, choose
commuting rank-two differences $M,N$ with $MNv\ne0$ for some $v$.
The resulting four-dimensional summand has basis $v,Mv,Nv,MNv$,
and the six-dimensional complement $W$ lies in their common kernel.
Write $J=\langle Mv,Nv,MNv\rangle$.

The third lower central subgroup $B=\gamma_3(P)$ has binary dimension
five and is spanned by the images of the action differences. Those
images all lie in $J\oplus W$ by the normalized pair argument.
Consequently $B=J\oplus W_0$ for a two-dimensional subspace $W_0$ of
$W$. Changes of basis of $W$ commute with $M,N$ and normalize $W_0$.
In the normalized pair count, the $W$ component of any difference
is determined by the image of $v$, which now has only $2^2$ possible
$W$ components. The four-dimensional block still has at most $2^3$
choices and the map from $W$ into $\langle MNv\rangle$ at most $2^6$.
Thus the list of candidates for completing a basis has size at most
$2^{11}$.

For $C_4\times C_2^8$, the coordinate change can transport the group
law, as in the [exponent-28 count](class_four_seed_m28.md).
The hyperplane $H=E[2]$ must contain $B$ since it contains every
difference image. Also $L=2E$ lies in $B$ since $E/B$ is elementary.
Each difference kills $L$, so $L$ lies in $\langle MNv\rangle\oplus W_0$,
the intersection of $B$ and the common kernel of $M,N$. There are
at most $(2^5-1)(2^3-1)$ such flags. The norm bound from the same
exponent-28 argument gives extension exponent $8\binom d2+6d$.
For elementary $E$, this exponent follows directly from a rank-two
difference and its equal-rank norm.

## Frattini subgroup with two cyclic four factors

For $E=C_4^2\times C_2^6$, an automorphism whose fixed subgroup has
rank eight fixes $E[2]$ pointwise. It then acts trivially on $E/E[2]$
by the doubling isomorphism from that quotient to $2E$. Its
difference maps $E$ into $E[2]$ and vanishes there. If every action
had this property, all products of differences would vanish and
the class would be at most three. Thus some action has fixed rank
below eight. In the extension count by minimum cohomology score,
the minimum is at most the highest score of those lower fixed-rank
involutions. The computation omits the terms above that cutoff and
retains all involutions in the cumulative candidate counts.

For maximal rank at least three in $C_4\times C_2^8$, use the
[norm refinement](cyclic_four_large_m30.md). For nonabelian $E$,
use the [nonabelian Frattini count](nonabelian_class_four_m30.md).
The other abelian types use the existing Frattini counts, including
the two refined exponent-eight profile counts.
