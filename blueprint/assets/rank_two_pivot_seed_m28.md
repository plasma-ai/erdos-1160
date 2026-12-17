# Class-three seeds with a normalized action and doubling map

The [integer computation](rank_two_pivot_seed_m28.py) counts class-three
seeds with elementary abelianization of rank $d$, logarithmic derived
order ten, and first commutator rank four. It improves the branches
where the maximum rank of an action difference is two or three.

As in the earlier count, set $E=P'$ and $B=\gamma_3(P)$. Both
$E/B$ and $B$ are elementary of dimensions four and six. The doubling
map $D:E/B\to B$ has rank at most four. It records the abelian
group $E$ with its distinguished subgroup $B$. Indeed, fixing bases
in $E/B$ and $B$ presents $E$ by adjoining four generators whose doubles
are the four columns of $D$. Every pair of basis changes transports
this presentation and the action differences simultaneously. The latter
form a subspace $U\le\operatorname{Hom}(E/B,B)$ whose images span $B$.
Some difference has rank at least two by the rank-one exclusion in
the earlier class-three proof.

Suppose the maximal rank of a difference is $r\in\{2,3\}$.
As the images span six dimensions, $r\dim U\ge6$. A nonzero $r$
by $r$ minor restricted to $U$ is a nonzero Boolean polynomial of
degree at most $r$. If $\dim U>r$, there are therefore at least two
rank-$r$ elements in $U$. In that case choose one of them, $J$,
different from $D$. This guarantees that the cyclic norm $D+J$
has positive rank. When $\dim U\le r$, allow a zero norm.

Normalize $J$ to the block matrix with $I_r$ in its top left and
zero elsewhere. Its stabilizer has source transformations of the
form

$$Q=\begin{pmatrix} A&0\\C&F\end{pmatrix},$$

where $A$ and $F$ are invertible of sizes $r$ and $4-r$. The target transformations have
top left block $A$, arbitrary top right block, zero bottom left block,
and invertible bottom right block of size $6-r$. This follows directly
from the equation that the target transformation times $J$ equals
$JQ$. The subgroup acting trivially on the source is normal. It
changes the lower rows of $D$ by all invertible row operations
and adds their combinations to each upper row. A canonical
representative for this subgroup is the reduced basis of the lower
row space with zero padding, and the upper rows reduced modulo
that space.

The remaining action on these canonical representatives is generated
by column additions within the rightmost $4-r$ columns, additions
from those columns to the first $r$, and the common transvections
in the first $r$ source and target coordinates. The latter add top
row $j$ to row $i$ and column $i$ to column $j$. Enumerating the
connected components under those transformations classifies the
orbits of $D$ under the stabilizer of $J$. Both ranks of $D$ and
$D+J$ are invariant on each orbit. At rank two there are 1,837
canonical representatives and 49 orbits. At rank three there are
14,136 representatives and 81 orbits.

For each fixed pair, an $s$-dimensional action image containing $J$
occurs in exactly $|\operatorname{GL}(s,2)|/(2^s-1)$ ordered
bases whose first element is $J$. All subsequent elements have rank
at most $r$, and summing any of them with $J$ again gives rank at most
$r$. For $r=2$ there are exactly 9,736 such maps, as counted in the
prior comparison. For $r=3$ use the prior upper bound by choosing
subspaces containing the two images. Excluding the span of the
previous basis elements gives the stated upper bound on basis
choices. Include the eligible orbits of $D$ for each dimension $s$.

The fixed subgroup for the action $1+J$ has order $2^{10-r}$. The norm
has rank $\operatorname{rank}(D+J)$, so its positive cyclic
cohomology groups have order $2^{10-r-\operatorname{rank}(D+J)}$.
Apply the same cyclic splitting bound as in the prior calculation.
The maximal rank four retains its previous bound.
