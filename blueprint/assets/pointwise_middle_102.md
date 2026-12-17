# The pointwise group-count comparison at exponents 102 through 330

For every integer $102\le m\le330$ and every positive integer $q<2^m$,
the comparison $g(q)<g(2^m)$ holds. Here $g(q)$ is the number of
group isomorphism classes of order $q$. Together with the
[comparison for $m\ge331$](pointwise_cutoff_331.md), this gives the
pointwise comparison from exponent 102 onwards.
[Erdős Problem 1160](https://www.erdosproblems.com/1160)

For mixed even orders write $q=2^a h$ with $a\ge1$ and $h>1$ odd.
Each row bounds the total number of groups of its type over all
orders up to $2^m$ in the stated finite comparison range.

| Groups | First exponent | Fraction of $g(2^m)$ |
| --- | ---: | ---: |
| Odd part three | 98 | $1/8$ |
| Solvable, odd parts five through fifteen | 99 | $1/4$ |
| Solvable, odd parts seventeen through thirty-one | 101 | $1/16$ |
| Solvable, odd parts at least thirty-three | 92 | $1/4$ |
| Nonsolvable, odd part fifteen | 57 | $1/128$ |
| Nonsolvable, odd part twenty-one | 86 | $1/128$ |
| Nonsolvable, odd parts at least thirty-three | 102 | $1/128$ |

The [cofactor-three proof](cofactor_three_cutoff_98.md), the
[solvable shell comparison](solvable_mixed_middle_110.md), and the
[fixed odd-part comparison](solvable_odd_parts_17_to_31.md)
give the first four bounds. The [nonsolvable shell proof](nonsolvable_middle_shells.md)
and the [odd-part-twenty-one proof](nonsolvable_cofactor_twenty_one.md)
give the other bounds. The odd-order theorem and Burnside's
two-prime theorem exclude any further nonsolvable odd parts below 33.
Summing the seven bounds gives $91g(2^m)/128$ for the mixed even orders,
so each individual mixed even order satisfies the strict inequality.

For odd $q$ the [cumulative odd-order theorem](odd_order_comparison.md)
already gives the strict inequality. For $q=2^r$ with $r<m$, direct
product with $C_2^{m-r}$ injects the isomorphism classes by cancellation.
Its image excludes $C_{2^m}$ for $m\ge2$. This establishes the
comparison for every $q<2^m$.

The [exact computation](pointwise_middle_102.py) regenerates the
finite kernel bounds in quarter-bits, checks them against the stored
table, and runs the mixed-even comparison scripts. The case range
here joins the uniform argument beginning at exponent 331.
