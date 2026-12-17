# The pointwise group-count comparison at exponents 65 through 101

For every integer $65\le m\le101$ and every positive integer $q<2^m$,
we have $g(q)<g(2^m)$, where $g(q)$ counts group isomorphism classes
of order $q$. The [comparison beginning at exponent 102](pointwise_middle_102.md)
then gives the inequality for every $m\ge65$.
[Erdős Problem 1160](https://www.erdosproblems.com/1160)

Write a mixed even order as $2^a h$, where $a\ge1$ and $h>1$ is odd.
Each row below bounds the number of groups in its family over all
orders below $2^m$ for $65\le m\le101$.

| Groups | Fraction of $g(2^m)$ |
| --- | ---: |
| Odd part three | $1/8$ |
| Odd parts five, seven, eleven or thirteen | $1/8$ |
| Solvable, odd parts nine or fifteen | $1/32$ |
| Solvable, odd parts seventeen through thirty-one | $1/16$ |
| Solvable, odd parts thirty-three through one hundred twenty-seven | $1/16$ |
| Solvable, odd parts at least one hundred twenty-nine | $1/4$ |
| Nonsolvable, odd part fifteen | $1/128$ |
| Nonsolvable, odd part twenty-one | $1/256$ |
| Nonsolvable, remaining odd parts at most 1023 | $1/128$ |
| Nonsolvable, odd parts at least 1025 | $1/256$ |

The [odd-part-three comparison](cofactor_three_cutoff_62.md),
[small prime comparison](small_prime_cofactors_cutoff_63.md),
[solvable odd parts nine and fifteen](cofactors_9_15_repaired_finite.md),
[solvable odd parts seventeen through thirty-one](solvable_odd_parts_17_to_31_cutoff_65.md),
and [larger solvable odd parts](solvable_large_middle_65.md)
give the first six bounds. Burnside's theorem makes all groups
with odd parts three, five, seven, eleven or thirteen solvable.
The six solvable fractions add to $21/32$.

The nonsolvable odd-part-fifteen bound follows from the
[finite cofactor-fifteen comparison](nonsolvable_middle_shells.md).
Odd part twenty-one uses the [smaller-kernel estimate](nonsolvable_cofactor_twenty_one_small.md)
through exponent 85 and the [finite odd-part-twenty-one table](nonsolvable_cofactor_twenty_one.md)
from exponent 86. The [small odd-part census](nonsolvable_small_odd_shells.md)
covers the other odd parts at most 1023, and the
[large odd-part computation](nonsolvable_large_shells.md) covers the remainder.
The nonsolvable fraction is $3/128$ over all relevant odd parts.
Thus the total mixed even count is strictly below $87g(2^m)/128$.

For odd $q$, the [cumulative odd-order theorem](odd_order_comparison.md)
gives the strict comparison. For $q=2^a<2^m$, cancellation gives an
injection on isomorphism classes by adjoining $C_2^{m-a}$ as a direct
factor. Its image excludes the cyclic group of order $2^m$.

The [exact computation](pointwise_middle_65.py) regenerates the kernel
tables for the finite comparisons and checks the constituent bounds.
