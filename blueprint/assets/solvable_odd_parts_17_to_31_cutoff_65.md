# Solvable odd parts seventeen through thirty-one from exponent 65

For every integer $m\ge65$, solvable groups of order below $2^m$
with odd part in $\{17,19,21,23,25,27,29,31\}$ together number less
than $g(2^m)/16$. The proof uses the
[fixed-Sylow encoding](all_group_moderate_odd_part.md#a-fixed-sylow-encoding)
and the [finite low-rank kernel comparisons](cofactor_three_cutoff_62.md).

## Quotient census

Put $P=O_2(G)$, $Q=G/P$, and let $T$ be a Sylow 2-subgroup of $Q$
of order $2^j$ and rank $r_T$. The Fitting subgroup $F$ of $Q$ is
nontrivial, nilpotent and odd, and $Q/F$ embeds in $\operatorname{Out}(F)$.
We show $j\le5$, $r_T\le3$, and at most $2^{31}$ possible quotient
types across all eight odd parts and all $j$.

For prime odd part $h$, $F=C_h$ and each $j$ gives at most one
semidirect product with cyclic $T$. The maximum $j$ is four.
There are at most 25 such quotients. For odd part 21, either
$F=C_{21}$ or $F=C_7$. In the former case $T$ embeds in the
order-four Sylow 2-subgroup of $\operatorname{Aut}(C_{21})$.
Choose generators of its subgroups to get at most
$\sum_{j=0}^2 4^j=21$ quotients. In the latter case $Q/F$ embeds
in $C_6$ with order three or six. It splits by coprimality,
giving at most two further quotients.

At odd part 25, $F$ has order 25 since $\operatorname{Aut}(C_5)$
lacks the factor five. For $F=C_{25}$, $T$ is cyclic of order at
most four. For $F=C_5^2$, its ambient Sylow 2-subgroup is the
order-32 group $C_4^2\rtimes C_2$ with the swap action.
Intersecting with $C_4^2$ shows that $T$ is at most three-generated.
Thus there are at most $6(1+32^3)$ quotients across all $j$.
[Odd-part 25 quotient analysis](solvable_odd_parts_17_to_31.md#small-quotient-ranks-for-odd-parts-twenty-five-and-twenty-seven)

At odd part 27, $F$ has order nine or 27. For order 27 the Sylow
2-subgroup of $\operatorname{Aut}(F)$ injects into that of
$\operatorname{GL}(3,3)$, namely $(C_8\rtimes C_2)\times C_2$ of order
32. Its abelian index-two subgroup of rank two shows that $T$ is
at most three-generated. The five group types of order 27 give at
most $6\cdot5\cdot32^3$ quotients across all $j$.

For $|F|=9$, its outer automorphism group has order at most 48 and
2-part at most 16. Choose a Sylow 2-subgroup of $Q/F$ in a fixed
Sylow 2-subgroup of that ambient group by conjugacy, and a generator
of the Sylow 3-subgroup. The number of embedded subgroups of order
$3\cdot2^j$ up to conjugacy is at most $16^j\cdot48$. For each
embedding, restriction to $C_3$ and cyclic cohomology on $Z(F)$ leave
at most nine extension classes. The two group types of order nine
allow at most $5\cdot2\cdot16^4\cdot48\cdot9$ quotients across
$j\le4$. The ambient Sylow group of $\operatorname{GL}(2,3)$ has a
cyclic index-two subgroup, so this case also satisfies the rank cap.
The displayed bounds sum to less than $2^{31}$.

## Extension weights over a marked Sylow subgroup

Fix a Sylow 2-subgroup $S$ of order $2^a$ and rank $d$, and a quotient
$Q$ from the census. There are at most $2^{jd}$ projections $S\to T$.
For one projection, write $d_0=d(P)$ for its kernel rank and $u$ for
the dimension of the $T$-coinvariants of $P/\Phi(P)$. The five-term
sequence and the rank presentation of $T$ give
$$u\le d-r_T+\dim H^2(T,\mathbb F_2)\le d+r_T(2j-1-r_T)/2.$$
Thus $u-j\le d+4$ for $0\le r_T\le\min(3,j)$ and $j\le5$.

Each $Q$-module with the prescribed $T$-restriction appears as a
direct summand of the induced module of dimension $h d_0$. Its
indecomposable summands form a fixed list of length at most
$h d_0$. Select at most $d_0$ entries and pad with dummy entries.
There are at most $\binom{(h+1)d_0}{d_0}\le[e(h+1)]^{d_0}$
choices by the elementary factorial lower bound. Since $h+1\le32$
and $e<2^{3/2}$, this costs at most $(13/2)d_0$ bits. For
$d_0=0$ there is one choice. The positions of each linear action
with the prescribed restriction are counted by the linear
centralizer of $T$, costing at most $u d_0$ bits by generation
from the coinvariants.

Lifts to outer actions fixing the exact $T$-action cost at most
$d_0(a-j-d_0)$ bits, and that fixed Sylow restriction determines
at most one extension with the chosen outer action. Combining the
three $d_0$ terms and maximizing their quadratic gives
$$d_0(a-j+u+13/2-d_0)\le(a+d+21/2)^2/4.$$
The unweighted multiplier over $S$, including the quotient census,
therefore has exponent at most
$$5d+(a+d+21/2)^2/4+31.$$
Counting projections up to automorphisms of $S$ allows the same
bound with $5d$ replaced by $8d$ for the multiplier times $|A_S|$.
The centralizer factor cancels against the image of the projection
stabilizer on $P/\Phi(P)$. The remaining shear exponent is at most
$(d-r_T)r_T\le3d$.
[Projection-orbit comparison](all_groups_odd_part_at_least_seventeen.md)

## Comparing with the dyadic order

For $a\ge57$ and $d\le5a/8$, use the weighted low-rank bound with
$W=2^{ad-d^2/2+13}$ from the cofactor-three estimates. These give
at most $2^{J(a+3)-a}$ in each of the strict and saturated or
binary-endpoint families. The abelian group bound by partitions
also satisfies this inequality. Write $x=d/a$. Relative to $W$,
the marked-Sylow multiplier has exponent at most
$$
(1/4-x/2+3x^2/4)a^2+[5x+(21/4)(1+x)]a+729/16.
$$
This is convex in $x$, so evaluate the endpoints $0$ and $5/8$.
The available difference is
$J(a+5)-J(a+3)=(4/9)a^2+(16/9)a+16/27$.
The exact inequalities hold at $a=57$ and increase in slack
for larger $a$. Each low-rank family therefore costs at most
$2^{-a}g(2^{a+5})$.

For $d>5a/8$ one has $d\ge36$ and $w=a-d\le3d/5$. The
[central extension comparison](frattini_extension_comparison.md)
with five dimensions has lower weight at least
$2^{(5/2)d^2-(7/2)d-25}/|A_S|$, since $D=d(d+1)/2\ge2w+5$.
Use $a\le8d/5$ in the multiplier with the automorphism factor.
The gain in its logarithm compared with the target weight is at
least
$$81d^2/100-503d/20-1337/16>d.$$
The inequality holds at $d=36$ and remains true after increasing
$d$. Every target exponent is $a+5\le m$ when the source order
occurs below $2^m$. There are at most $d+1$ integers $a$ at fixed
$d$. The sum of the low- and high-rank fractions is bounded by
$$3\cdot2^{1-57}+\sum_{d\ge36}(d+1)2^{-d}<1/32.$$

For $a\le56$, the [finite kernel table](unweighted_finite_kernels.tsv)
and the rank bound $(a+1)2^{a^3/8}$ give bounds for $g(2^a)$.
Add the maximum multiplier exponent
$$5a+(2a+21/2)^2/4+31.$$
Over the 57 possible $a$, the maximum rounded-up exponent is
17981. Allow six bits to add the terms, giving 17987. This is
below $J(65)$ by $13237/27>5$, and hence below $J(m)-5$ in the
stated range. These smaller Sylow orders cost less than $g(2^m)/32$.
Adding the bounds proves the fraction $1/16$. The
[exact computation](solvable_odd_parts_17_to_31_cutoff_65.py) verifies the
quotient and coefficient arithmetic with the finite kernel table.
