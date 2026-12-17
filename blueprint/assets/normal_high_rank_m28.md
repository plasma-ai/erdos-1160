# Normal Sylow ranks 16 through 26 at order 201326592

The [integer computation](normal_high_rank_m28.py) bounds groups of order
$3\cdot 2^{26}$ with a normal Sylow subgroup and Sylow 2-subgroup
rank from 16 through 26. The weighted subtotal has base-two logarithm
$1253.828054$ and is below $2^{-35}$ times the Higman lower bound
with parameters $(18,10)$.

At rank 16 the Frattini subgroup has order $2^{10}$. Use the refined
Frattini-1024 bound. Its elementary central term counts all
10-dimensional subspaces of the dimension-136 relation space. Replace
that term by the rectangular shear orbit count. At rank 17 the
Frattini subgroup has order $2^9$. Use the Frattini-512 bound, with
the same replacement of its elementary central term for dimension
nine in the dimension-153 relation space. These replacements use the
[same argument as at exponent 27](normal_high_rank_m27.md).

At rank 18 the Frattini order is $2^8$. The parameterized small
Frattini counts at rank 18 cover that rank and every higher rank at
exponent 26, using shear orbits for elementary central Frattini
subgroups. Multiply each rank-$d$ subtotal by the normal-Sylow
weight $2^d+|\operatorname{GL}(d,2)|_3$.

```sh
python3 -B normal_high_rank_m28.py
```
