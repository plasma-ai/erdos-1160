# Rank twelve with a normal Sylow subgroup at order $3\cdot2^{24}$

The [exact computation](normal_rank_twelve_m26.py) bounds this contribution
by less than $1/256$ of the Higman lower bound for $g(2^{26})$
with parameters $(17,9)$. The base-two logarithm of the upper bound
is $1001.935484$.

For a fixed rank-twelve kernel $P$, use the normal Sylow weight
$2^{12}+|\operatorname{GL}(12,2)|_3$. To count kernels of order
$2^{24}$, take quotients by central involutions in the last nonzero
lower central layer down to order $2^{22}$, or until an abelian
quotient is reached. Each lift increments the logarithm of the
derived order and preserves the rank, and the class stays the same
or increments. The first commutator rank is unchanged if the lifted
class is at least three and can increase by at most one when the
lifted class is two. Use the tracked `normal_rank_ten_m25` cohomology
estimate over these transitions. For each quotient, its total
immediate lifts across all next profiles are bounded by one power
of two, so maximizing the remaining lift cost gives a valid bound.

At order $2^{22}$ write $(k,c,f)$ for the logarithm of the derived
order, the class, and the rank of the first commutator layer. Use
the improved Frattini-1024 count from [`normal_rank_eleven_m25.py`](normal_rank_eleven_m25.py)
for ordinary seeds. The maximum two-lift cost among their profiles
is 273. If an abelian seed is reached above this order, count its
types by partitions, with at most one subsequent lift.

Separate the following seeds of order $2^{22}$.

- At $(10,3,f)$ with $f=4,5,6$, apply the [rectangular action count](class_three_rank_action_m26.md).
- At $(10,4,4)$, use the [class-four Frattini count](rank_four_class_four_m26.md).
- At $(8,3,2)$, use the [class-three count with two units of abelianization excess](rank_two_slack_two_m26.md).
- At $(9,3,4)$, all lower central layers from the second onward are elementary. Use the Jacobi restriction on the commutator subspace followed by one Gaussian count, as in the tracked `normal_rank_ten_m25` class-three seed argument.
- At $(10,2,10)$, the abelianization and derived subgroup are each elementary. The transgression of the latter gives at most ${78\brack10}_2$ extensions.
- At $(8,4,1)$ and $(8,5,1)$, use the separate count below.

For the final two profiles, the abelianization of order $2^{14}$ has one factor
of order eight or two of order four, with its other factors of order
two. Thus the cyclic second layer has order two or four, the latter
requiring two order-four factors. If its order is two, iterated
commutators show all subsequent layers are elementary. As the
third layer is nontrivial, Jacobi forces the nonzero commutator
form on the abelianization modulo two to be decomposable, as in the
rank-one case of the tracked Jacobi restriction. Each of the
${12\brack 2}_2$ decomposable forms allows $2^{12}$ choices of
central extension class, from the kernel of the map from second
cohomology to alternating forms. Jacobi also implies that the
third layer has rank at most two, because if $t=[x,y]$ generates the
second layer, its commutators with $x,y$ span the third layer.
Sum over the possible widths of every remaining layer, with total
logarithmic derived order fixed at $k=8$. If the second layer is
elementary, count the remaining layers by Gaussian coefficients
in their respective second cohomology spaces. These layers lie
in the derived subgroup, so their transgressions are injective and
the corresponding subspaces classify central extensions up to
change of kernel basis.

If the second layer has order four, the same Jacobi argument gives
third layer logarithmic order at most four. The first extension
has at most $2^{81}$ possibilities by the universal coefficient
bound from `normal_rank_ten_m25`. For each subsequent central layer
of order $2^u$, there are at most $2^u$ abelian kernel types, and
each contributes at most $2^{u\dim H^2(Q,\mathbb F_2)}$ cohomology
classes over the quotient $Q$. This follows by filtering the kernel
with cyclic factors of order two and using the long exact sequence.

Run from the directory containing this file.

~~~sh
python3 -B normal_rank_twelve_m26.py
~~~
