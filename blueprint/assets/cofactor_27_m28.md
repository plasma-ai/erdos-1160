# The group count at order $27\cdot2^{23}$

All groups of this order are solvable by Burnside's theorem. The
[integer computation](cofactor_27_m28.py) applies the existing Fitting
subgroup count for odd part twenty-seven with Sylow exponent 23.
The later rank table supplies all required kernel exponents through 23.
When the proper Fitting subgroup acts trivially on the coset kernel,
the quotient by this subgroup has order $3\cdot2^{23}$. Its count is
bounded by the dedicated odd-part-three estimate from the comparison at
exponent 25.
[Fitting subgroup count](cofactors_27_63_m23.md) ·
[Quotient count](cofactor_three_m25.md)

The computation verifies $g(27\cdot2^{23})<2^{1262}$ and
$256g(27\cdot2^{23})<H$, where $H$ is the Higman lower bound at order
$2^{28}$ for quotient dimension 18 and central Frattini dimension 10.

```sh
python3 -B cofactor_27_m28.py
```
