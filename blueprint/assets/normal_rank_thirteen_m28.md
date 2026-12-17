# Ranks ten through thirteen at order $3\cdot2^{26}$

The [integer computation](normal_rank_thirteen_m28.py) bounds the combined
contribution of these ranks by less than $1/256$ of the Higman
lower bound for $g(2^{28})$ with parameters $(18,10)$. The normal
Sylow weight of each rank-$d$ kernel is $2^d+|\operatorname{GL}(d,2)|_3$.

| Kernel rank | Weighted upper logarithm to base two |
| --- | ---: |
| 10 | 1259.718953 |
| 11 | 1276.042512 |
| 12 | 1278.681096 |
| 13 | 1280.789860 |

Use the [central quotient recurrence for the previous comparison](normal_rank_thirteen_m27.md),
with target Sylow order $2^{26}$. For a kernel of order $2^n$ write $k$
for its logarithmic derived order and $s=n-d-k$ for its abelianization
excess. For $s\le1$, remove entire elementary lower central layers
after a possible partial removal of the last layer at seed order
$2^{d+10}$. If the quotient chain has class three at or above that
order, count the largest such quotient directly. It can then be
extended by adding full layers that increase class. Every lift uses
the [rank-four cohomology bound](rank_four_pencil_m28.md) when applicable.

The class-three seeds use the Jacobi first-layer count and the
earlier action count when the abelianization is elementary. The
profile with logarithmic derived order ten and first commutator
rank four uses the [normalized action and doubling maps](rank_two_pivot_seed_m28.md).
At the base order, the [class-four seed refinement](class_four_seed_m28.md)
and the [class-five seed count](class_four_rank_action_m27.md)
apply to elementary abelianization. The computation uses the stronger
of the refined Frattini-1024 total and a direct profile bound when
available. For $s\ge2$, the [direct seed count](larger_excess_seed_m27.md)
removes one full lower central layer at a time, followed by the
single central lifts from the seed. The ordinary profiles use one
common Frattini-1024 total times their maximum lift multiplier.

Run from the directory containing this file.

```sh
python3 -B normal_rank_thirteen_m28.py
```
