# Ranks seven through nine at order $3\cdot2^{22}$

The contribution to groups with a normal Sylow subgroup from Sylow 2-subgroups
of ranks seven, eight, and nine is below $2^{770}$ and below one two hundred
fifty-sixth of the Higman lower bound for $g(2^{24})$.

For ranks seven and eight, use the
[profile-sensitive central quotient recurrence](ranks_seven_eight_1048576.md).
At each profile take the smaller of the existing extension exponent and the
[refined pencil exponent](s3_rank_three.md). Replace the abelian Frattini
contribution to each seed count by the
[refined count for abelian groups of order 1024](rank_nine_abelian_seed.md),
using the same generator ranks as the seeds. The other seed contributions and
the set of allowed profile transitions are unchanged.

For rank nine use the [class-three separation recurrence](rank_nine_2097152.md)
with the same refined abelian Frattini count. The
[integer computation](lower_ranks_4194304.py) applies the weight
$2^d+|\mathrm{GL}(d,2)|_3$ for each rank $d$.

| Rank | Base-two logarithm of the weighted upper bound |
| --- | ---: |
| 7 | 752.081797 |
| 8 | 766.654164 |
| 9 | 769.217732 |
| Combined | 769.443209 |

The Higman lower bound with quotient rank 15 and Frattini rank 9 has base-two
logarithm $777.580971$. The computation compares the sum with this rational bound
using exact integers.

~~~sh
python3 -B lower_ranks_4194304.py
~~~
