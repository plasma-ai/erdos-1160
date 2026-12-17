# Odd part three in the exponent-28 comparison

The only order with odd part three in $(2^{27},2^{28}]$ is
$3\cdot2^{26}$. Its number of groups is below $2^{1281.556}$ and less
than one two hundred fifty-sixth of the Higman lower bound with
parameters $(18,10)$. The [integer computation](cofactor_three_m28.py)
checks the comparison exactly.

When neither Sylow subgroup is normal, the action on the three Sylow
2-subgroups gives an $S_3$ quotient. The established whole-layer
count for a kernel of order $2^{25}$ gives an upper exponent of
$1238.913600$. For the normal Sylow cases use the weight
$2^d+|\mathrm{GL}(d,2)|_3$ for a rank-$d$ Sylow 2-subgroup, as in the
[exponent-27 calculation](cofactor_three_m27.md).

The [low-rank count](normal_low_ranks_m28.md) covers ranks one through
nine, with a combined bound below $2^{-17}$ of the Higman comparison.
The calculations for [ranks fourteen and fifteen](normal_ranks_fourteen_fifteen_m28.md)
and [ranks sixteen through twenty-six](normal_high_rank_m28.md) together
contribute less than $2^{-10}$ of the comparison.

## Ranks ten through thirteen

Use the [grouped central lifts](normal_rank_thirteen_m28.md) from
the previous comparison with target exponent $26$. When the
abelianization has excess at most one, group consecutive extensions
with the same resulting class and stop at the last class-three
profile, if one occurs. Each resulting central elementary abelian
kernel lies in the derived subgroup, so it gives an injective
transgression and a Gaussian subspace count. For larger excess,
use the single-step lift recurrence and the direct counts for selected
seed profiles. Both lift recurrences use the new
[rank-four pencil bound](rank_four_pencil_m28.md) on the dimension of
the second cohomology when the commutator layer has rank four.

For the class-three seed with elementary abelianization, derived
exponent ten and first rank four, normalize an action pivot and count
doubling maps up to its stabilizer. The
[normalized action count](rank_two_pivot_seed_m28.md) reduces the
allowance for action differences of maximum rank two and three.
For the class-four seed with first rank four, the
[nonabelian Frattini count](nonabelian_class_four_m28.md) uses the
nontrivial center action, while the
[abelian refinement](class_four_seed_m28.md) restricts the compatible
flags and cyclic norms for Frattini type $C_4\times C_2^8$.

Run the combined computation from the directory containing this file.

```sh
python3 -B cofactor_three_m28.py
```
