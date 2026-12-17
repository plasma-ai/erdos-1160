# The solvable groups of order $21\cdot2^{22}$

Apply the [cofactor 21 proof](cofactor21_m25.md)
at Sylow exponent twenty-two. For a solvable group $G$ of this
order, let $P=O_2(G)$ and let $A$ be the Fitting subgroup of
$G/P$. The proof gives $A=C_{21}$ or $A=C_7$.

For $A=C_{21}$, the computation runs the existing full Fitting
count with exponent twenty-two. For $A=C_7$, the quotient
$(G/P)/A$ has order $3\cdot2^j$ for $j=0$ or $j=1$. If the
order-seven lift acts nontrivially on $P$, the existing
proper Fitting count runs with $|P|=2^{22-j}$. The tables in
`screen_16777216.kernels` give the number of possible kernels
at each rank up to exponent twenty-two.

If the order-seven lift acts trivially on $P$, it is normal
in $G$ and splits by Schur–Zassenhaus. The complement has
order $3\cdot2^{22}=12582912$. An irredundant generating set
has at most twenty-three elements, since adjoining each
generator at least doubles the size of the subgroup generated
so far. Thus there are at most $6^{23}$ actions on $C_7$ per
complement. The
[tracked bound at order 12582912](order_12582912.md)
bounds the number of complements.

The [integer computation](cofactor21_m27.py) checks that the
solvable count is below $2^{-128}$ times the Higman lower
bound for $g(2^{27})$. Run from the directory containing this file.

~~~sh
python3 -B cofactor21_m27.py
~~~
