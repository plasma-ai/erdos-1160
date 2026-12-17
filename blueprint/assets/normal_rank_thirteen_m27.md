# Ranks twelve and thirteen with a normal Sylow subgroup at order $3\cdot2^{25}$

The [integer computation](normal_rank_thirteen_m27.py) bounds the combined
rank-twelve and rank-thirteen contribution by less than $1/64$ of
the Higman lower bound for $g(2^{27})$ with parameters $(17,10)$.
The combined upper bound is $1.2060\%$ of that lower bound.
For a fixed rank-$d$ Sylow 2-subgroup, the normal Sylow weight is
$2^d+|\operatorname{GL}(d,2)|_3$.

For a rank-$d$ kernel of order $2^n$, write $k=\log_2|P'|$,
$c=\operatorname{cl}(P)$, $f=d(P'/\gamma_3(P))$, and $s=n-d-k$.
Take a central involution in the last nonzero lower central layer
while the group is nonabelian, until reaching order $2^{d+10}$ or
a rank-$d$ abelian group. Quotienting preserves $d,s$ and decreases
$n,k$ by one. The class drops by at most one, and $f$ stays the same
unless quotienting a class-two group, when it decreases by at most
one. At any step, a bound on the quotient's second cohomology
gives one bound for the number of central lifts across all next
profiles. Taking the maximum remaining lift cost over those
profiles therefore bounds the number of continuations.

When $s\le1$, the abelianization has at most one cyclic factor of
order four, and the remaining factors have order two. All lower
central layers from the second onward are elementary. Consecutive
quotients inside the same layer can be grouped into one central
elementary extension, whose transgression counts it by a Gaussian
coefficient. From a seed of class $c$ one may first augment its
last layer without changing class. Each successive augmentation
then adds an entire layer and increases the class by one. Separate
paths that pass through class three at order at least $2^{d+10}$.
Use their largest class-three quotient as the seed, and count it
directly. From this seed the grouped lifts must increase the class.
The computation counts those seeds with the Jacobi first-layer and
Gaussian bounds, and also applies the [sharper action counts](normal_rank_actions_m27.md)
when the abelianization is elementary and the third layer has
rank at least three.

For other seeds of order $2^{d+10}$, use the refined Frattini-1024
count from the previous comparison, with the largest applicable
lift multiplier. Separate the elementary-abelianization profiles
$(k,c,f)=(10,4,4),(10,4,5),(10,5,4)$. The first two use the
[class-four seed bounds](class_four_rank_action_m27.md), taking
the minimum with the regular-block count. The third uses the
class-five seed bound in the same proof. Eight larger-excess
profiles also have [direct seed counts](larger_excess_seed_m27.md).
The single-step lifts for these profiles include the previous
cyclic first commutator refinement when $s=2$. Count abelian
seeds of larger order by partitions and apply the same central
lift recurrence.

Run from the directory containing this file.

~~~sh
python3 -B normal_rank_thirteen_m27.py
~~~
