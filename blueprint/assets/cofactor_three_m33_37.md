# Odd part three at comparison exponents 33 through 37

For every $33\le m\le37$, the number of groups of order
$3\cdot2^{m-2}$ is below $1/32$ of the Higman lower bound for
$g(2^m)$. This is the only order with odd part three in
$(2^{m-1},2^m]$. The [integer computation](cofactor_three_m33_37.py)
checks the full bound at each exponent.

The uniform normal Sylow estimates for
[ranks one through nine](normal_low_ranks_30_to_52.md),
[ranks ten and eleven](normal_middle_ranks_30_to_52.md), and
[ranks twelve and thirteen](normal_ranks_twelve_thirteen_uniform.md)
give a total below $1/128$ of the Higman lower bound. The computation
uses their direct integer bounds in this finite interval.

For the other normal Sylow ranks, at $m=33$ use the
[grouped profile count](normal_inner_high_ranks_m30.md)
and [small-Frattini count](normal_high_ranks_m30.md). At $m=34,35$
use the grouped count at rank fourteen and the exact-form table
for every larger rank. At $m=36,37$ use that table for all ranks
from fourteen onward. The [table computation](normal_large_ranks_m34_52.py)
compiles the prescribed source and regenerates the rows used in
the calculation. Each row is multiplied by its normal Sylow
action weight. The resulting higher-rank subtotal is below
$1/1024$ of the Higman lower bound at each of these exponents.

For neither-normal Sylow groups, use the
[mod-two multiplier recurrence](s3_mod_two_bridge_m30.py).
It counts the $S_3$ extensions after quotienting the normal
2-core, using the pencil cohomology bounds through first
commutator rank six in the central lift counts. Its exact
computation gives less than $1/128$ of the Higman lower bound at each
exponent in this interval. The three bounds sum to less than
$1/32$ of that lower bound.

The aggregate accepts optional first and last exponents, inclusive.
Run it from the directory containing this file.

~~~sh
python3 -B cofactor_three_m33_37.py
~~~
