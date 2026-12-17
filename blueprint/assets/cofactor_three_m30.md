# Odd part three at comparison exponents 30 through 32

For each $m$, the only order with odd part three in $(2^{m-1},2^m]$
is $3\cdot2^{m-2}$. The [integer computation](cofactor_three_m30.py) checks
the following bounds.

| $m$ | Upper exponent | Fraction of the Higman lower bound |
| --- | --- | --- |
| 30 | $1600.574022$ | Less than $1/1024$ |
| 31 | $1778.434263$ | Less than $1/8192$ |
| 32 | $1970.617586$ | Less than $1/32$ |

When neither Sylow subgroup is normal, the action on the three
Sylow 2-subgroups gives an $S_3$ quotient with a kernel of order
$2^{m-3}$. The established whole-layer count gives upper exponents
$1574.445709$ and $1774.554835$ at $m=30,31$. At $m=32$, the computation
uses [refined multiplier and whole-layer counts](s3_early_bridge.md).
The normal cases use the same
normal Sylow action weights as the [exponent-29 count](cofactor_three_m29.md).

The uniform counts for [ranks one through nine](normal_low_ranks_30_to_52.md),
[ranks ten and eleven](normal_middle_ranks_30_to_52.md), and
[ranks twelve and thirteen](normal_ranks_twelve_thirteen_uniform.md)
apply to all $m\ge30$. At ranks fourteen through $m-14$, the
[grouped profile count](normal_inner_high_ranks_m30.py) uses the previous
seed pools, the refined [class-three action bound](class_three_action_m30.md),
and the [central lift count](full_kernel_lifts_m30.md). It divides the
class-two groups and the class-three stops by profile before continuing
to the target. The [higher ranks](normal_high_ranks_m30.md) have Frattini
order at most $2^{11}$ and use the direct small-Frattini counts.

Run the combined computation from the directory containing this file.

~~~sh
python3 -B cofactor_three_m30.py
~~~
