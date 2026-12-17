# The groups with odd parts 25 and 49

The [exact calculation](prime_square_odd_parts_m25.py) gives
$g(25\cdot 2^{20})<2^{639}$, $g(49\cdot 2^{19})<2^{543}$, and a
combined bound below $2^{639}$.

Write the order as $2^ap^2$ with $p=5$ or $7$. By Burnside's
$p^aq^b$ theorem, every such group $G$ is solvable. Put $P=O_2(G)$
and $Q=G/P$. The Fitting subgroup $A$ of $Q$ is nontrivial and odd
because $O_2(Q)=1$. If $|A|=p$, the self-centralizing property of the
Fitting subgroup gives an embedding $Q/A\hookrightarrow\operatorname{Aut}(C_p)$.
This contradicts $p\mid |Q/A|$ since $|\operatorname{Aut}(C_p)|=p-1$.
Hence $A$ is an odd Hall subgroup of order $p^2$, isomorphic to
$C_{p^2}$ or $C_p^2$. Schur–Zassenhaus gives $Q=A\rtimes T$, and the
same self-centralizing property embeds $T$ in $\operatorname{Aut}(A)$.

The two cases use `cofactors_15_45.group_bound` with the following
Sylow 2-subgroups of the automorphism group on the character group of
$A$. The enumeration uses Frobenius multiplication by 2 throughout.

- For $A=C_{p^2}$, use multiplication by all units $u$ modulo $p^2$
  satisfying $u^{(p-1)_2}=1$. There are four for $p=5$ and two for $p=7$.
- For $A=C_5^2$, multiplication of the first coordinate by 2 and
  the coordinate swap generate $(C_4\times C_4)\rtimes C_2$. Its
  order is 32, the 2-part of $|\operatorname{GL}(2,5)|$.
- For $A=C_7^2$, identify the two coordinates with $\mathbb F_{49}$
  using a generator $i$ with $i^2=-1$. Multiplication by an element
  of order 16 and field conjugation $x+iy\mapsto x-iy$ generate a
  group of order 32, the 2-part of $|\operatorname{GL}(2,7)|$.

For the action of $A$ on $P$, the routine uses Sylow generator rank
one for $C_{p^2}$ and two for $C_p^2$. It uses the same kernel bounds,
intertwiner counts, and relator value counts as in the cofactor 45
calculation. The rank-indexed kernel bound needs $|P|\le 2^{20}$.

Run from the directory containing this file.

```sh
python3 -B prime_square_odd_parts_m25.py
```
