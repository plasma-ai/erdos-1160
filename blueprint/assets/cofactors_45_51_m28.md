# Solvable groups of odd parts 45 and 51 at exponent 28

The solvable counts at orders $45\cdot2^{22}$ and $51\cdot2^{22}$
sum to less than $H/128$, where $H$ is the Higman lower bound for
$g(2^{28})$ with quotient dimension eighteen and Frattini dimension
ten. The [integer computation](cofactors_45_51_m28.py) checks this with the
earlier Sylow coset-image bounds at the new Sylow exponent.

At odd part 45 the two possible odd Fitting subgroups and their
Sylow 2-automorphism groups are the ones in the
[cofactor-45 calculation](cofactors_15_45.md).
At odd part 51 use the cyclic odd Fitting subgroup $C_{51}$ and
its automorphism group $C_2\times C_{16}$, as in the
[cofactor-51 calculation](order_6684672.md).
The odd character degrees and quotient presentations are fixed by
these possibilities. For a possible 2-complement of order $2^j$ in
the coset image, take the rank counts at kernel order $2^{22-j}$.
If the odd subgroup is normal, take the rank counts at order $2^{22}$.
The [existing rank tables](screen_16777216.py)
cover all these kernel orders.

Run from the directory containing this file.

```sh
python3 -B cofactors_45_51_m28.py
```
