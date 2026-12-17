# Five large composite odd parts in the exponent-28 comparison

The combined number of solvable groups of orders $2^{19}\cdot405$ and
$2^{20}h$ for $h\in\{135,189,225,243\}$ is less than $H/2^{149}$,
where $H$ is Higman's lower bound on $g(2^{28})$ with rank $18$ and
Frattini dimension $10$.

The [fixed-Sylow proof](solvable_odd_heavy_m26.md) applies to any odd
cofactor for which the table counts at $h$ and its prime-power divisors
are available. It counts quotients by the largest normal $2$-subgroup
using their odd Fitting subgroups, then counts the possible extensions
for each quotient and each Sylow $2$-subgroup. The largest odd cofactor is
$405$ and the largest prime-power divisor is $243$. Both table lookups
are within the range of the recorded complete counts.

For a Sylow $2$-subgroup of order $2^{19}$ use the
[established rank bounds](order_1572864.md). For order $2^{20}$ use the
[next set of rank bounds](order_3145728.md). The
[exact computation](solvable_high_odd_m28.py) sums the five bounds and compares
their sum with $H/2^{149}$ by integer multiplication.
