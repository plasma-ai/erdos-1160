# The solvable groups of order $21\cdot 2^{21}$

The [cofactor 21 argument at exponent twenty](cofactor21_m25.md)
applies at exponent twenty-one. Put $P=O_2(G)$ and let $A$ be the
Fitting subgroup of $G/P$. The classification $A=C_{21}$ or
$A=C_7$ and all the linear, automorphism, and relator counts
depend on the odd part and on the order and rank of $P$.

For $A=C_{21}$, run the same full Fitting count with exponent
twenty-one. For $A=C_7$, the quotient by $A$ has order
$3\cdot2^j$ with $j\in\{0,1\}$. Hence the two nontrivial action
counts now use $|P|=2^{21-j}$. For each rank they use the previous
maximum over the fixed dimension and the two nontrivial
multiplicities of the binary $C_7$ module. The existing rank
tables in `screen_16777216.kernels` cover these exponents.

If the order-seven lift of $A=C_7$ acts trivially on $P$, it
is normal in $G$ and splits by Schur–Zassenhaus. Its complement has
order $3\cdot2^{21}=6291456$. A minimal generating set for that
complement has size at most twenty-two, since each new generator
at least doubles the order of the subgroup generated so far.
There are at most $6^{22}$ actions on $C_7$ per complement.
The [existing bound at order 6291456](order_6291456.md)
therefore supplies the count for this branch.

The [integer computation](cofactor21_m26.py) checks that the sum of
both Fitting branches is below $2^{-100}$ times the Higman
lower bound at $2^{26}$. The two branch bounds have base-two
logarithms approximately $815.274600$ and $826.783544$.
Their sum has base-two logarithm approximately $826.784039$.
Run from the directory containing this file.

~~~sh
python3 -B cofactor21_m26.py
~~~
