# Odd cofactors 5, 9, 15, and 45 at m=22

The [integer computation](cofactors_5_9_15_45_m22.py) verifies a combined solvable
count below $2^{524}$ for $5\cdot 2^{19}$, $9\cdot 2^{18}$,
$15\cdot 2^{18}$, and $45\cdot 2^{16}$. The Higman lower bound for
$g(2^{22})$ uses quotient dimension fourteen and central Frattini
dimension eight. The two-prime orders five and nine times powers of two
are entirely solvable by Burnside's theorem.

For cofactor five the [two Sylow cases and coset-kernel count](cofactors_5_9_27.md)
apply with Sylow exponent nineteen. The coset quotient types and lift counts
are independent of that exponent. The only new kernel inputs are the
[rank-specific order-$2^{19}$ bounds](order_1572864.py).
The tracked cofactor-five function can be reused by exposing its Sylow
exponent as a parameter with default eighteen.

For cofactors nine, fifteen, and forty-five the [character count](cofactors_15_45.md)
already takes the Sylow exponent as a parameter. Evaluate it at eighteen,
eighteen, and sixteen, respectively.

```sh
python3 -B cofactors_5_9_15_45_m22.py
```
