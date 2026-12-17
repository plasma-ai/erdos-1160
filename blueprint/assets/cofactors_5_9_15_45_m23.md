# Odd cofactors 5, 9, 15, and 45 at m=23

The [integer computation](cofactors_5_9_15_45_m23.py) bounds the combined solvable
count at $5\cdot2^{20}$, $9\cdot2^{19}$, $15\cdot2^{19}$, and
$45\cdot2^{17}$ by $2^{617}$, below the Higman lower bound for $g(2^{23})$
with dimensions $(15,8)$. Burnside's theorem gives solvability for all
groups at the first two orders.

The [earlier cofactor arguments](cofactors_5_9_15_45_m22.md)
apply at the new Sylow exponents. They only require 2-group counts up to
order $2^{20}$, all available from the
[earlier rank tables](screen_4194304.py).

```sh
python3 -B cofactors_5_9_15_45_m23.py
```
