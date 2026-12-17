# The solvable groups of order $21\cdot2^{23}$

Apply the [cofactor-21 argument](cofactor21_m25.md)
at Sylow exponent twenty-three. For a solvable group $G$ of this
order, let $P=O_2(G)$ and let $A$ be the Fitting subgroup of $G/P$.
The argument gives $A=C_{21}$ or $A=C_7$.

If $A=C_{21}$, the same faithful complement and extension counts
use kernels of order $2^{23-j}$ for $j=0,1,2$. If $A=C_7$ and the
order-seven lift acts nontrivially on $P$, the quotient by $A$ has
order $3\cdot2^j$ for $j=0,1$. The same fixed and moving module
counts therefore use kernels of order $2^{23-j}$. The
[rank table](prime_odd_parts_m26.md)
covers all three exponents. At exponent twenty-three it recovers
the kernel counts by dividing out the normal Sylow weight from
each rank bound in the odd-part-three comparison at exponent 25.

If the order-seven lift acts trivially on $P$, it is normal in
$G$ and splits by Schur–Zassenhaus. Its complement has order
$3\cdot2^{23}$. An irredundant generating set for the complement
has at most twenty-four elements, since adjoining each generator
at least doubles the order of the subgroup generated so far.
Thus there are at most $6^{24}$ actions on $C_7$ per complement.
The [odd-part-three calculation](cofactor_three_m25.md)
bounds the number of complements.

The [integer computation](cofactor21_m28.py) checks that the solvable
count is below $H/2^{128}$, where $H$ is the Higman lower bound
at parameters $(18,10)$. Run from the directory containing this file.

```sh
python3 -B cofactor21_m28.py
```
