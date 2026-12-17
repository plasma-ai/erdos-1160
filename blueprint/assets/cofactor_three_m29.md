# Odd part three in the exponent-29 comparison

The only order with odd part three in $(2^{28},2^{29}]$ is
$3\cdot2^{27}$. Its number of groups is below $2^{1435.212}$ and less
than one hundred twenty-eighth of the Higman lower bound with
parameters $(19,10)$. The [integer computation](cofactor_three_m29.py)
checks this comparison exactly.

When neither Sylow subgroup is normal, the permutation action on the
three Sylow 2-subgroups gives an $S_3$ quotient. The established
whole-layer count for a kernel of order $2^{26}$ gives an upper
exponent below $1399.956$. For the normal Sylow cases use the weight
$2^d+|\mathrm{GL}(d,2)|_3$ for a rank-$d$ Sylow 2-subgroup, as in the
[exponent-28 calculation](cofactor_three_m28.md).

The [low-rank calculation](normal_low_ranks_m29.md) gives the bounds
for ranks one through nine. At ranks ten and eleven, use the previous
grouped count with target exponent 27 in the
[middle-rank computation](normal_middle_ranks_m29.py). Its combined count
is below one two hundred fifty-sixth of the comparison.

At ranks twelve and thirteen the recurrent counts use the direct
Frattini-1024 seed estimates and the rank-four pencil cohomology bound
from exponent 28. The new [grouped count for larger excess](grouped_larger_excess_m29.md)
allows central kernels of non-elementary abelian type, using the
transgression to count automorphism orbits. The
[class-three count](normalized_class_three_m29.md) for first and third
commutator layers of dimension five normalizes a rank-two action
pivot and uses the resulting bounds on cyclic norm rank. The direct
[width-one and width-two count](narrow_third_layer_m29.md) covers
class-three stops with a small third layer. The
[rank-twelve and rank-thirteen computation](normal_rank_thirteen_m29.py)
bounds their total by $2^{-14}$ times the comparison.

The other normal Sylow cases use the grouped seed recurrences at
[ranks fourteen and fifteen](normal_ranks_fourteen_fifteen_m29.md)
and the direct [higher-rank counts](normal_high_rank_m29.md).

Run the combined computation from the directory containing this file.

~~~sh
python3 -B cofactor_three_m29.py
~~~
