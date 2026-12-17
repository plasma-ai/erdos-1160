# Odd part three at comparison exponents 38 through 41

For every $38\le m\le41$, the number of groups of order
$3\cdot2^{m-2}$ is below $1/32$ of the Higman lower bound on
$g(2^m)$. The [aggregate computation](cofactor_three_m38_41.py) combines
the normal and neither-normal Sylow estimates by exact arithmetic.

The [uniform low-rank](normal_low_ranks_30_to_52.md),
[middle-rank](normal_middle_ranks_30_to_52.md), and
[ranks twelve and thirteen](normal_ranks_twelve_thirteen_uniform.md)
estimates give less than $1/128$ of the Higman lower bound for
the normal Sylow cases at ranks at most thirteen. At exponents
forty and forty-one, the last two ranks use the one-step central
quotient continuation from exponent thirty-nine. For ranks at
least fourteen, the [exact-form table](normal_large_ranks_m34_52.md)
regenerates the rank bounds and multiplies them by the normal Sylow
action weights. These ranks contribute less than $1/256$ of the
Higman lower bound throughout the stated range.

The [neither-normal computation](s3_split_exact.md) counts the extensions
of the 2-core by $S_3$. It separately bounds the groups whose
order-three action fixes the derived subgroup. For the other
groups it uses the derived-split C++ recurrence and the common
upper ceiling for reflection ranks. Absolute bounds from the
fixed-kernel count replace the recurrence where the exact screen
already gives the required margin. The neither-normal subtotal is
below $1/128$ of the Higman lower bound for every exponent in the
interval. Adding the three contributions gives the claim.

Run from the directory containing this file with a C++17 compiler and GMP available
through `pkg-config`. The aggregate builds both C++ computations in
temporary directories. It accepts optional first and last exponents,
inclusive.

~~~sh
python3 -B cofactor_three_m38_41.py
~~~
