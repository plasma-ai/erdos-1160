# Uniform rank-ten and rank-eleven normal Sylow counts

For every $m\ge30$, groups of order $3\cdot2^{m-2}$ having a normal
Sylow subgroup and a Sylow 2-subgroup of rank ten or eleven contribute
less than $2^{-10}$ times the Higman lower bound for $g(2^m)$.

The [integer computation](normal_middle_ranks_30_to_52.py) applies the
[exponent-29 grouped recurrence](cofactor_three_m29.md) at
target exponent $m-2$. The seed order, direct profile counts and
transition inequalities are unchanged. Every central quotient chain
either reaches its order-$2^{d+10}$ seed, a class-three stop, or an
abelian group. Thus the same counting argument applies with any larger
target exponent. Caches depending on the target are cleared before
and after each evaluation. For $30\le m\le52$ the computation checks the
combined inequality by integer arithmetic. The least margin is
greater than eleven bits, at $m=30$.

For the uniform tail, the finite computation anchors the weighted subtotal
at $m=40$ below $2^{3766}$. Every rank-$d$ group at the next order in
the chain has a central involution in its nontrivial Frattini subgroup.
Quotienting by it preserves $d$. For a group of order $2^n$ and derived
order exponent $k\le n-d$, the tensor multiplier inequality bounds
the cohomology dimension by $(d-1)(n+k)/2+d$. For $d=10,11$ and
$n\ge38$ this is at most $10n-44$. The abelian bound also falls below
this ceiling. A central lift thus costs at most $10n-44$ bits. Summing
from $n=38$ for $q=m-40$ lifts gives an upper exponent
$$
3766+331q+5q^2.
$$
The weights for normal Sylow actions depend only on $d$, so they are
already included in this continuation.

Use the Higman lower exponent
$J(m)=2m^3/27-4m^2/9+2m/9-2$. Subtracting the continuation exponent and
the ten-bit allowance from $J(40+q)$ gives
$$
J(40)-3776-\frac{97}{9}q+\frac{31}{9}q^2+\frac{2}{27}q^3.
$$
The cubic term is nonnegative. The minimum of the quadratic correction
is $-97^2/(4\cdot31\cdot9)$, whose magnitude is below $J(40)-3776$.
The computation checks that last comparison over rational numbers.
[Higman polynomial comparison](depth_three_normal_sylow.md)

Run the finite computation from the directory containing this file.

~~~sh
python3 -B normal_middle_ranks_30_to_52.py
~~~
