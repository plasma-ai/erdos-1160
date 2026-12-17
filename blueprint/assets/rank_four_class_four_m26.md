# Rank-twelve class-four seeds with first commutator rank four

Consider a group $P$ of order $2^{22}$, rank twelve, class four,
derived order $2^{10}$, and first commutator rank four. Its
abelianization is elementary abelian, hence $E=\Phi(P)=P'$.
The number of such groups is below $2^{703}$.

## Elementary abelian Frattini subgroup

Fix $Z=\gamma_4(P)\subset U=\gamma_3(P)\subset E$ as a flag by
changing the basis of $E$. The dimension of $U$ is six and the
dimension $z$ of $Z$ is between one and five. Since $E$ is abelian,
the conjugation action factors through $V=P/E=C_2^{12}$.
Each difference $T=\tau-1$ for an action element $\tau$ maps
$E$ to $U$, maps $U$ to $Z$, and kills $Z$. It has $T^2=0$.
All such differences in the image commute.

An action image consisting only of rank-one differences and the
identity would give class at most three. For any two commuting
square-zero differences of rank one, their products have image in
the intersection of the two image lines, by commutativity. When
the lines coincide, each difference kills that line. Thus both
products always vanish. This would give $[E,P,P]=1$, contradicting
$[E,P,P]=\gamma_4(P)\ne1$.

Fix the image $S$ of a possible difference of rank $r$, and put
$j=\dim(S\cap Z)$. The number of $S$ with these dimensions is
${z\brack j}_2{6-z\brack r-j}_2 2^{(z-j)(r-j)}$. Choose the
intersection with $Z$ and the projection to $U/Z$, then choose a
linear map from this projection to the quotient of $Z$ by the
intersection. A map with image $S$ kills $S+Z$, since it kills $Z$
and squares to zero. It maps the $6-r-z+j$ dimensions of
$U/(S+Z)$ into $S\cap Z$, and the remaining four dimensions into
$S$. Hence the number of choices for a fixed $S$ is bounded by
$2^{j(6-r-z+j)+4r}$.

Sum these counts through rank $r$, including the identity, to
bound the list of elements of an action image of maximum rank
$r$. Here $2\le r\le5$. An action is determined up to change of
basis of $V$ by its elementary abelian image. The usual ordered
basis bound gives the number of images from this list. Splitting
off a cyclic factor acting by a maximum-rank element gives the
cohomology exponent $(10-r)\binom{12}2+12(10-2r)$ for each
action. Sum over $z$ and $r$.

## One cyclic factor of order four

If $E=C_4\times C_2^8$, let $h$ be the rank of the fixed subgroup
of an involution acting on $E$. When $h=9$, the entire $E[2]$
is fixed, since the 2-torsion of the fixed subgroup also has
rank nine. For each such action element $\tau$, its difference
$\tau-1$ has image in $E[2]$, since $2E$ is fixed. If every
element has $h=9$, all products of differences again vanish and
the class is at most three. The trivial action also cannot give
class four.

In the existing exact profile count for this type, classify an
action image by the least cohomology exponent attained by its
involutions. The least exponent is at most the largest exponent
from an involution with $h<9$. The two profiles with $h=9$ and
nonidentity action have respective exponents $702$ and $690$,
both above that largest exponent. Retain these involutions when
counting possible bases at smaller exponents. Omit the trivial
action and the two buckets at $702$ and $690$.

For the remaining abelian Frattini types and for the nonabelian
types, use the existing unrestricted Frattini-1024 seed counts.
The [integer computation](rank_four_class_four_m26.py) combines the four
branches and checks their sum below $2^{703}$. The same calculation
can use another generator rank in the cohomology exponents. If the
first commutator rank is $f$, the elementary calculation uses
$\dim U=10-f$ and $\dim(E/U)=f$ in the flag count.

~~~sh
python3 -B rank_four_class_four_m26.py
~~~
