# Solvable groups with odd parts nine and fifteen at exponent 28

Let $H$ be the Higman lower bound for $g(2^{28})$ with Frattini
quotient dimension 18 and Frattini subgroup dimension 10. The
[integer computation](cofactors_9_15_m28.py) bounds the sum of the solvable group
counts at $9\cdot2^{24}$ and $15\cdot2^{24}$ strictly below $H/128$.
Every group of the first order is solvable by Burnside's two-prime theorem.

The earlier Sylow coset argument applies at Sylow exponent 24.
For a solvable group $G$ of either order, let $P=O_2(G)$ and let $A$
be the Fitting subgroup of $G/P$. The odd part of $|G/P|$ equals the
odd part of $|G|$. The Fitting subgroup $A$ has odd order, is abelian,
and is self-centralizing in $G/P$. For odd part nine, the only
proper nontrivial possibility for $A$ is $C_3$, whose automorphism
group order is coprime to the missing factor three. For odd part fifteen,
the analogous possibilities $C_3$ and $C_5$ have automorphism group
orders coprime to the respective missing factors five and three.
Consequently $A$ has the full odd order and $G/P=A\rtimes T$ for a
2-subgroup $T$ of $\operatorname{Aut}(A)$.

The quotient list, its presentations and its action profiles are therefore
the same as in the prior odd-part-nine and odd-part-fifteen counts. For
each $T$, the 2-kernel has order $2^{24}/|T|$. The rank-indexed bounds
through exponent 24 are those used in the exponent-27 prime odd-part
comparison. These bounds also count the order-$2^{24}$ Sylow subgroups
in the case where the odd Hall subgroup is normal.

Run the computation from the directory containing this file.

```sh
python3 -B cofactors_9_15_m28.py
```
