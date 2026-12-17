# Odd cofactors 5, 9, 15, and 45 at m=24

The [integer computation](cofactors_5_9_15_45_m24.py) bounds the combined
solvable count at $5\cdot2^{21}$, $9\cdot2^{20}$, $15\cdot2^{20}$, and
$45\cdot2^{18}$ by $2^{711}$. The sum is below $2^{-66}$ times the Higman
lower bound for $g(2^{24})$ with quotient dimension fifteen and Frattini
dimension nine. Burnside's two-prime theorem gives solvability for every
group at the first two orders.

The [earlier cofactor arguments](cofactors_5_9_15_45_m23.md) apply at the
new Sylow exponents. The possible images of the Sylow coset actions,
their presentations, and the character degrees are fixed by the odd
cofactor. The lift bounds depend on the Sylow exponent through the order
and rank of the kernel. The rank tables up to exponent twenty-one are
available from the [previous screen](screen_8388608.py).

```sh
python3 -B cofactors_5_9_15_45_m24.py
```
