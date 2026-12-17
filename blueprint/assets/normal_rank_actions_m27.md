# Refined normal Sylow seeds at exponent 27

The [exact computation](normal_rank_actions_m27.py) sharpens the class-three
and class-four seed counts with elementary abelianization and derived
subgroup of order $2^{10}$.

## Class three, first layer of rank four

Use the rectangular action count from [the exponent-26 comparison](class_three_rank_action_m26.md).
The action differences are maps from a four-dimensional space to a
six-dimensional space. For the maximal-rank-two case, the computation
computes the rank-two pivot neighborhood exactly. Normalize a pivot
to have columns $(1,2,0,0)$ in binary coordinates. List the zero map,
then every map onto a line, then every map onto a plane. The lines are
indexed by their nonzero vector. Each plane is enumerated once by its
nonzero vectors $x<y<x+y$ in the integer ordering of binary coordinates.
For each chosen image, enumerate all four columns in the image and
retain the surjective tuples. Binary elimination on the columns after
adding the pivot gives 9,736 admissible maps. Higher maximal ranks use
the bounds from the previous comparison. The two largest class-three
seed bounds with first rank four, at generator ranks twelve and
thirteen, have logarithms $676.530226$ and $780.526777$.

## Class four, maximal rank two

Write $E=P'=\Phi(P)$ and assume first that $E$ is elementary. The
abelianization acts on $E$ as an elementary abelian group. For an
action $\tau$, its difference $\tau-1$ is square-zero. These differences
commute. The class-four condition means there are two differences
$M,N$ with $MN\ne0$, since $\gamma_4(P)=[E,P,P]$. A rank-one difference
has zero product with every commuting square-zero map. Its image is
a line preserved by the other map, which vanishes on this line by
nilpotence. Hence if the maximal rank is two then $M,N$ both have rank two.

Choose $v$ with $MNv\ne0$. The vectors $v,Mv,Nv,MNv$ are independent,
as follows by successively applying $MN$, $M$, and $N$ to a relation.
They span a copy $A$ of the regular module $\mathbb F_2[x,y]/(x^2,y^2)$,
where $M,N$ act as multiplication by $x,y$. The remaining summand $W$
can be chosen in the common kernel of $M$ and $N$. In detail, the
images of $M,N$ lie in $A$ by rank two. For every $w$, write
$Mw=aMv+bMNv$ and $Nw=a'Nv+cMNv$. Commutation shows $a=a'$, so
subtracting $av+bNv+cMv$ leaves a vector in their common kernel.
Choose $W$ as a complement to $\langle MNv\rangle$ in that kernel.
Thus all such pairs are conjugate by a change of basis of $E$.

For any other action difference $R$, commutation implies that its
$A$ to $A$ block is multiplication by $a_1x+a_2y+a_{12}xy$.
There is no constant term since $R$ is square-zero on $\langle xy\rangle$.
The $A$ to $W$ block vanishes on $x,y,xy$ and the $W$ to $A$ block
lands in the span of $xy$. The $W$ to $W$ block must vanish. To
see this, replace $1+R$ by its product with one of $1+M$, $1+N$
if necessary to ensure that at least one of $a_1,a_2$ is nonzero.
This product has the same $W$ to $W$ block in its difference and
still has rank at most two. Its image contains $xy$ and a vector
with nonzero $x,y$ projection, so any nonzero $W$ component in the
image of an input in $W$ would raise its rank above two. There are
therefore at most $2^{3+6+6}=2^{15}$ candidate action differences
relative to the normalized pair. For each possible action image
rank $s$, count ordered basis completions of the fixed pair and
divide by $\prod_{j=2}^{s-1}(2^s-2^j)$.

## Other maximal ranks and non-elementary Frattini types

If $E=C_4\times C_2^8$, all action differences take values in
$H=E[2]$ since $E/H$ has order two. They kill $L=2E$. Use binary
coordinates on the ten-dimensional vector space with a high and
low bit for the order-four factor. The addition law of $E$ is
vector addition with one carry into $L$ whenever both inputs lie
outside $H$. The action differences are linear in these coordinates.
The automorphism group of $E$ contains the full vector-space
stabilizer of $L\subset H$, since this stabilizer preserves the
carry law. The rank-two normalization just proved now counts
conjugacy up to this stabilizer with at most one copy for each
possible flag $L\subset H$. There are $(2^{10}-1)(2^9-1)$ such flags.

For rank $r\ge3$, use the standard class-four flag count from
[the exponent-26 comparison](rank_four_class_four_m26.md).
In the cyclic-four type, $\gamma_3(P)$ lies in $H$ and contains $L$
because $E/\gamma_3(P)$ is elementary. Thus there are at most two
orbits of the flag $\gamma_4(P)\subset\gamma_3(P)$ for each choice
of dimensions, distinguished by whether $\gamma_4(P)$ contains $L$.
Use the same square-zero matrix count for each flag.

A difference of rank $r$ gives fixed group order $2^{10-r}$.
The norm has rank $r$ for elementary $E$. For $E=C_4\times C_2^8$
the norm has rank at least $r-1$, by adding the rank-one doubling
map. Apply the cyclic cohomology bound with positive cyclic orders
at most $2^{10-2r}$ and $2^{11-2r}$, respectively. All other abelian
types and the nonabelian types of $E$ use their general Frattini-1024
counts, with the refined exponent-eight profile counts from the
exponent-26 comparison. The resulting rank-twelve class-four seed
bound with first rank four has logarithm $687.114217$.
