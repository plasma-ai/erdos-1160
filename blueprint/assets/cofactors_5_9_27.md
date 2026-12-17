# Odd cofactors five, nine, and twenty-seven at m=21

All groups at these orders are solvable by Burnside's two-prime theorem.
The computation bounds them against the Higman count with quotient dimension
thirteen and central Frattini dimension eight.

For $5\cdot2^{18}$ apply the two normal-Sylow cases and the neither-normal
case in the [cofactor-five argument at m=20](cofactors_5_9_15_27.md).
Change the Sylow exponent to eighteen and use the available rank bounds
for groups of order $2^{18}$. The quotient over the Sylow coset action
kernel is still $C_5\rtimes C_2$ or $C_5\rtimes C_4$ in the
neither-normal case.

For $9\cdot2^{17}$ use the [cofactor-nine character calculation](odd_cofactor_262144.md)
with the Sylow exponent set to seventeen.

For $27\cdot2^{16}$ start from the [cofactor-twenty-seven argument at m=20](cofactors_5_9_15_27.md).
Use Sylow exponent sixteen. In the case of a proper Fitting subgroup
of order nine and trivial action on the coset kernel, the quotient
has order $3\cdot2^{16}=196608$. Use its [dedicated bound](order_196608.py).

In the full Fitting case, fix the order-twenty-seven group $A$ and a
Sylow 2-subgroup $B$ of $\operatorname{Out}(A)$. Count each subgroup
$T\le B$ by its order $2^j$ and Frattini rank $s$. The Burnside basis
theorem gives $|\mathrm{GL}(s,2)|\cdot 2^{(j-s)s}$ ordered generating
tuples for each such $T$. These are the bases of $T/\Phi(T)$ and
their lifts. The lists of generating tuples of distinct subgroups
are disjoint. Since $|B|\le32$, there are at most
$$
\left\lfloor \frac{32^s}{|\mathrm{GL}(s,2)|\cdot 2^{(j-s)s}}\right\rfloor
$$
choices of $T$ for these parameters. In particular, order sixteen
and rank three allow at most $24$ subgroups. For each image choose
one ordered generating set in the normalizer count. The number of
relators is bounded by $s(s+1)/2+s(j-s)$, with the same further
refinement of the conjugation maps for $j=s=3$ as in the earlier
proof.

Run from the directory containing this file.

These commands use [`cofactors_5_9_27.py`](cofactors_5_9_27.py).

```sh
python3 -B cofactors_5_9_27.py
```
