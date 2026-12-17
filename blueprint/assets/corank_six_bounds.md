# Frattini rank eight at order 16384

For a group $P$ of order $2^{14}$ with Frattini rank eight, write $E=\Phi(P)$ and $V=P/E=C_2^8$. The group $E$ has order $64$. The [integer computation](corank_six_bounds.py) bounds the number of isomorphism classes of such $P$ by

$$
6493075874459672830210525918612242962623845548672070359<2^{183}.
$$

The sum of the contributions at ranks eight through eleven, weighted by $2^d+\lvert\mathrm{GL}(d,2)\rvert_3$, is below $2^{193}$. The other ranks in that sum are covered by the [corank-five bounds](corank_five_bounds.md).

## Action counts

Retain the outer-action method and cyclic spectral-sequence estimate of the [order-8192 proof](corank_four_bounds.md). If every element of a possible elementary abelian action image belongs to a specified set of at most $I$ elements, the number of such images is at most

$$
F(I)=\sum_{0\le r\le\lfloor\log_2 I\rfloor}
\left\lfloor\frac{\prod_{i=0}^{r-1}(I-2^i)}{\lvert\mathrm{GL}(r,2)\rvert}\right\rfloor.
$$

Each ordered basis has at most $I-2^i$ choices for the next vector, since the span of the prefix already contains $2^i$ elements of the specified set. Divide by the number of ordered bases per subgroup.

The Sylow $2$-subgroups of $\operatorname{Aut}(C_2^6)$ and $\operatorname{Aut}(C_4\times C_2^4)$ each have exactly 1952 elements whose squares are one, including the identity. For the elementary case use $\mathrm{UT}(6,2)$ and count strictly upper triangular binary matrices $N$ whose squares vanish. To extend a size-$j$ matrix $N$ of rank $r$ by one column and a zero bottom row, the new column must lie in $\ker N$. There are $2^r$ columns in $\operatorname{im}N$ that leave the rank unchanged, and $2^{j-r}-2^r$ that increase it by one. Starting with the empty matrix, this gives a recurrence by size and rank. In the other case write $E=\langle t\rangle\times B$ with $t$ of order four and $B=C_2^4$. Choose the Sylow $2$-subgroup whose elements have the form

$$
t\mapsto \epsilon t+b,\qquad x\in B\mapsto 2\lambda(x)t+Lx,
$$

where $\epsilon\in\{1,3\}$, $b\in B$, $\lambda\in B^*$, and $L\in\mathrm{UT}(4,2)$. These give all automorphisms whose action on $B$ modulo $2E$ is in $\mathrm{UT}(4,2)$, a subgroup of order $2^{15}$, which is the full $2$-part of the automorphism group. Squaring gives the conditions

$$
(L-I)^2=0,\qquad (L-I)b=0,\qquad
\lambda(L-I)=0,\qquad \lambda(b)=0.
$$

These are the conditions for a strictly upper triangular binary matrix of size six with middle block $L-I$, top row $\lambda$ over that block, and last column $b$ next to it to have square zero. Its unrestricted top-right corner encodes $\epsilon$. Thus the two action counts can use the same $F(1952)$.

For an abelian kernel of rank $e$, when every nonidentity difference $\tau-1$ has image of order two, the [rank-one lemma](corank_five_bounds.md) gives at most $2(2^e-1)B(e)$ images, where $B(u)=\sum_r{u\brack r}_2$. For $E=C_{2^s}^a\times C_2^b$ with $s\ge2$ and $a,b\ge1$ the following smaller bound holds up to conjugacy:

$$
2\bigl(2a(b+1)+(a+1)b-2\bigr).
$$

To prove it, use decompositions $E/2E=A\oplus B$ and $E[2]=A\oplus B$ with $\dim A=a,\dim B=b$. Each automorphism induces on the two spaces matrices of forms

$$
\begin{pmatrix}L&0\\ C&M\end{pmatrix},
\qquad
\begin{pmatrix}L&D\\ 0&M\end{pmatrix},
$$

with $L$ and $M$ invertible and $C,D$ independently arbitrary. These joint actions all occur, by lifting $L$ to the homocyclic factor and choosing the two off-diagonal homomorphisms independently.

In the common-image case write each difference as $u\ell$ with the same nonzero $u\in E[2]$, and let $W$ be the subspace of functionals $\ell$. If $u\in A$, normalize $u$ within $A$. On $(E/2E)^*=A^*\oplus B^*$ its stabilizer acts by all shears $B^*\to A^*$, the full group on $B^*$, and the stabilizer of $\operatorname{ann}(u)$ on $A^*$. The shears eliminate the graph part of $W$ over its projection on $B^*$. The remaining choices, up to action, are the dimension of that projection and the type of $W\cap A^*$ by dimension and containment in $\operatorname{ann}(u)$. In dimension zero and dimension $a$ there is one type each, and every other dimension gives at most two. This gives at most $2a(b+1)-1$ nonzero $W$.

If $u$ has nonzero $B$ component, normalize $u=b_0\in B$. The condition $(u\ell)^2=0$ puts $W$ in the dual of $(E/2E)/\langle b_0\rangle$. The stabilizer of $u$ induces the full parabolic preserving $B/\langle b_0\rangle$. Shears give subspace orbits indexed by the dimension of intersection with $A^*$ and dimension of projection to $(B/\langle b_0\rangle)^*$, at most $(a+1)b-1$ nonzero choices. Finally duality $E\cong\operatorname{Hom}(E,\mathbb Q/\mathbb Z)$ swaps common images with common kernels and gives the factor two.

## Abelian kernels of order 64

For $E=C_2^6$ with trivial action, use the shear and permutation Burnside count at $(d,w)=(8,6)$. For rank-one actions there are at most ten conjugacy classes by the [rank-one lemma](corank_five_bounds.md). Each has fixed logarithm five and cyclic cohomology logarithm four, giving an exponent bound of $5\binom82+4\cdot8=172$. If there is an element with difference rank at least two, then both $\lvert(\tau-1)E\rvert$ and $\lvert(\tau+1)E\rvert$ are at least four. Its fixed logarithm is at most four and cyclic cohomology logarithm at most two, giving an exponent bound of $4\binom82+2\cdot8=128$. The last case has at most $F(1952)$ images up to conjugacy.

The abelian non-elementary types have ranks one through five with multiplicities $1,3,3,2,1$ by the partitions of six. For each type of rank $e$, consider the following ranges.

- The trivial action and the action image generated by negation contribute at most $2\cdot2^{36e}$. The fixed space for negation has logarithm $e$, and the norm is zero.
- If some element has both difference and norm images of order at least four, the cohomology exponent is at most $128$, as in the elementary case. There are at most $B(e(6-e)+\binom e2)$ images, using the Frattini bound on the automorphism group. For $e=5$ the unique kernel is $C_4\times C_2^4$, so use the smaller $F(1952)$ bound.
- Suppose some element has difference image of order at least four, and no element has both images of order at least four. Every element has either its difference image or its norm image of order at most two. The possible maps in the image lie among at most $2(1+(2^e-1)^2)$ automorphisms, counting the identity and maps with rank-one differences, then including their negatives. Use $F$ of this bound. An element with difference image of order at least four gives a fixed logarithm of at most four. At $e\le4$ its cyclic cohomology logarithm is at most four, so the cohomology exponent is at most $144$. At $e=5$ such an element differs from negation, whose difference image has order two. Its norm image is therefore nontrivial, improving the cohomology exponent to $136$.
- If all differences have image of order at most two and the action image is neither trivial nor generated by negation, choose an element different from both. This gives a fixed logarithm of five and cyclic cohomology logarithm at most $\min(e,4)$, for a cohomology exponent of at most $140+8\min(e,4)$. Use the rank-one image bound, with the smaller form for the three types $C_8\times C_2^3$, $C_4^2\times C_2^2$, and $C_4\times C_2^4$.

## Nonabelian kernels of order 64

There are $267-11=256$ such types. Their centers have order at most sixteen. If $\lvert Z(E)\rvert\le8$, the cochain estimate gives a cohomology exponent of at most $108$. If the center has order sixteen and the action on it is nontrivial, an element acting nontrivially gives a fixed logarithm of at most three and hence a cyclic cohomology logarithm at most three. This gives the same exponent $108$. A trivial action on a non-elementary center of order sixteen also gives exponent at most $108$, because its rank is at most three. There are at most $B(15)$ action images per kernel in these cases. [Horn's group counts](https://groups.quendi.de/gap/grps.json)

The last case is $Z(E)=C_2^4$ with trivial action on the center. The subgroup of $\operatorname{Out}(E)$ fixing the center pointwise has Sylow $2$-order at most $2^7$. Indeed $E/Z(E)$ is elementary abelian of rank two because it has order four and cannot be cyclic. Its automorphism group has $2$-part two. In the kernel on this quotient, each chosen lift of a quotient generator can be modified by one element of the fixed center, giving at most $2^8$ automorphisms. Dividing by the four inner automorphisms leaves the Sylow bound. The number of action images is at most $B(7)$, with cohomology exponent at most $144$.
