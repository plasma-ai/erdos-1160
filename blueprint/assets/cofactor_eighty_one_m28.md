# Solvable groups of order $81\cdot2^{21}$

The fixed-Sylow bound for this order is less than $H/256$, where $H$
is the Higman lower bound at exponent 28 with quotient dimension 18
and Frattini dimension 10.

Use the [fixed-Sylow count](solvable_odd_heavy_m26.md)
with odd part 81 and Sylow exponent 21. Its census of quotients by the
normal 2-subgroup depends on the odd part and is valid at this Sylow
exponent. For each Frattini rank, insert the
[rank bound at order $2^{21}$](order_6291456.md).
The [exact computation](cofactor_eighty_one_m28.py) sums the quotient and
extension counts and compares the result with $H$ by cross multiplication.

Run the computation from the directory containing this file.

```sh
python3 -B cofactor_eighty_one_m28.py
```
