# Absolute bounds for four prime odd parts at exponents 33 through 42

For every $33\le m\le42$, the number of groups of order below
$2^m$ with odd part 5, 7, 11 or 13 is less than $H_m/2^{22}$,
where $H_m$ is the largest Higman class-two lower bound at $2^m$.

Use the [fixed-rank count](solvable_odd_parts_at_least_33.md)
and the three [absolute action weights](prime_odd_four_bridge.md).
At kernel order $2^n$ and rank $d$, those weights count the
normal Sylow cases and the two possible Sylow sizes in the
neither-normal cases. Their comparison exponents are $n+3$,
$n+4$ and $n+5$.

For $26\le n\le39$, also use $\lfloor H_{n+2}\rfloor$ as an upper
bound on the number of groups of order $2^n$. The map
$P\mapsto P\times C_3$ injects those groups into the groups
of order $3\cdot2^n$, since the Sylow 2-subgroup recovers $P$.
The odd-part-three comparison at exponent $n+2$ gives an upper
bound smaller than $H_{n+2}$ at that order. The needed counts are
covered by the [exponent-28 comparison](cofactor_three_m28.md),
the [cumulative comparison through 32](cumulative_29_32.md),
the [upper-half bounds through 37](cofactor_three_m33_37.md),
and [the upper-half bounds through 41](cofactor_three_m38_41.md).
The prime counts therefore use only odd-part-three bounds at
smaller comparison exponents.

The [exact computation](prime_odd_four_absolute_33.py) takes the smaller
kernel count for each rank, sums the weighted contributions and
checks the ten comparisons with the exact Higman fractions.
Its callable `bound(m)` returns the integer upper count.

```sh
python3 -B prime_odd_four_absolute_33.py
```
