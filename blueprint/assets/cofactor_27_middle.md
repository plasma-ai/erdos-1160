# Cumulative odd-part-27 counts from exponent 28 through 65

For each $28\le m\le65$, the number of isomorphism classes of groups of
order below $2^m$ with odd part $27$ is less than $H_m/2^{21}$. Here
$H_m$ is the largest [Higman class-two lower bound](order_4096.md) at
order $2^m$ over all Frattini ranks. Every group of order $2^a\cdot27$
is solvable by Burnside's two-prime theorem.

For each $a$ apply the [odd-part-27 quotient and extension counts](cofactor_27_outer_census.md).
For a pure $2$-group of order $2^n$ at rank $d$, use the minimum of
the elementary exponent $nd(n-d)/2$, the
[ordinary depth rank exponent](ordinary_depth_defined_rank_bounds.md)
and the [equivariant rank exponent](solvable_large_middle_65.md) when their
respective rank computations apply. Use upward rounding to an integer
before exponentiating with base two. The computation regenerates both rank
tables up to $n=60$.

The proper Fitting branch with trivial action charges a quotient of
order $3\cdot2^a$. Bound its normal Sylow cases and the neither-normal
case with the same rank bounds. In the latter case the quotient by its
largest normal $2$-subgroup is $S_3$. For kernel order $2^n$ and rank
$d$, choose the order-three action in a fixed Sylow $3$-subgroup of the
automorphism group, of size at most $|\operatorname{GL}(d,2)|_3$. The
[exact inversion weight](order_12288.md) bounds the number of inverting
involutions and square lifts. Maximize it over the moving multiplicity
after multiplying by the total bound for the order-three actions.

The [integer computation](cofactor_27_middle.py) sums the five groups of
order $27$ and every order $2^a\cdot27$ with $1\le a\le m-5$. It compares
the sum to $H_m/2^{21}$ by cross multiplication at all 38 exponents.
