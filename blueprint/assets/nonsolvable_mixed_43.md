# The nonsolvable subtotal at exponents 43 through 64

For every $43\le m\le64$, the number of nonsolvable groups with
order below $2^m$ is less than $25g(2^m)/1024$. The
[exact computation](nonsolvable_mixed_43.py) generates one shared
fixed-rank kernel table and checks each of the following counts.

| Odd part | Upper ratio | Evidence |
| --- | ---: | --- |
| 15 | $1/256$ | [Cofactor fifteen](nonsolvable_cofactor_fifteen_middle.md) |
| 21 | $1/256$ | [Marked presentations](nonsolvable_cofactor_twenty_one_small.md) |
| 45 | $1/1024$ | [Marked presentations and finite envelope](nonsolvable_cofactor_forty_five.md) |
| 63 | $1/256$ | [Marked presentations](cofactor_sixty_three.md) |
| Other odd parts below 1024 | $1/128$ | [Refinement through 48](nonsolvable_small_odd_refinement.md) and [base census from 47](nonsolvable_small_odd_shells.md) |
| Odd parts above 1024 | $1/256$ | [Shell count](nonsolvable_large_shells_tighter.md) |

The rank generator covers kernel orders through $2^{58}$.
For the four named odd parts the computation takes the smaller of
the ranked absolute count and the available relative Frattini
weight, except for odd part 45 from $m=53$ where the finite
absolute envelope applies. For the remaining small odd parts,
the sharper quotient table covers $m=43,\ldots,48$ and the
base narrow count covers $m=47,\ldots,64$. The large-shell
calculation checks the complete finite range it was proved for.

The [full nonsolvable bridge](nonsolvable_cutoff_26.md)
has the same upper fraction from $m=26$ through 102. This computation
covers the segment used by the pointwise comparison from
exponent 43.
