# Frattini ranks nine and ten at order 8192

Let $P$ be a group of order $2^{13}$ with Frattini rank $d$, let $E=\Phi(P)$, and put $w=13-d$ and $V=P/E$. For $d=9,10$, the [integer computation](corank_four_bounds.py) gives the following bounds.

| Rank | Upper bound |
| ---: | ---: |
| 9 | 8653318637832343039823903493535615871524934 |
| 10 | 1498376458590256053404596235201531456540 |

## Elementary central Frattini subgroup

Suppose $E$ is central elementary abelian of rank $w$. Write $U$ for the universal square and commutator module of dimension $D=d(d+1)/2$ over $\mathbb F_2$. In a basis $e_1,\ldots,e_d$ of $V$, the basis of $U$ consists of the square symbols $q(e_i)$ and the polar symbols $b(e_i,e_j)$ for $i<j$. We have

$$
q(v)=\sum_i v_iq(e_i)+\sum_{i<j}v_iv_jb(e_i,e_j),\qquad
b(v,v')=q(v+v')+q(v)+q(v').
$$

The relator values determine a surjection $U\to E$ and the kernel determines the group with the chosen basis of $V$. This follows from the presentation by lifts of that basis, with squares and pairwise commutators specified in the central elementary abelian group $E$. Consequently the number of groups is at most the number of orbits on codimension-$w$ subspaces of $U$ under any chosen subgroup of $\mathrm{GL}(d,2)$. This is the exponent-two class-two counting method of Eick and O'Brien. [Eick and O'Brien, §4.2.1](https://doi.org/10.1017/S1446788700001166)

The [Burnside computation](elementary_central_burnside.py) uses the subgroup consisting of permutations $\sigma$ of the first $d-1$ basis vectors and shears $e_d\mapsto e_d+v$ with $v$ in their span. Its order is $2^{d-1}(d-1)!$. Conjugation by a shear changes $v$ by any element of $\operatorname{im}(\sigma-1)$. This image consists of vectors of even parity on each cycle of $\sigma$. Thus it suffices to count shear vectors by their parity on each cycle, with multiplicity $2^{d-1-c}$ for $c$ cycles. Cycles of equal length can be permuted when choosing parity representatives. The computation multiplies by their binomial multiplicities and by the number of permutations of each cycle type.

For each representative matrix $A$ on $V$, form its matrix on $U$ using $q$ and $b$. The odd part of its order divides the odd part $M$ of the least common multiple of the cycle lengths. Indeed the order of $A$ divides twice that least common multiple. The distinct primary polynomials divide $x^M-1$. For each irreducible factor $p(x)$ of degree $s$, successive differences of the nullities of $p(A)^i$ on $U$, divided by $s$, give the columns $\lambda_i'$ of its block partition. For a submodule with columns $\mu_i'$, the number of choices in this primary component equals

$$
\prod_i (2^s)^{\mu'_{i+1}(\lambda_i'-\mu_i')}
{\lambda_i'-\mu_{i+1}'\brack\mu_i'-\mu_{i+1}'}_{2^s}.
$$

This is the Birkhoff submodule formula. Different primary components give independent choices, and each component submodule contributes dimension $s\sum_i\mu_i'$. The count for invariant subspaces of dimension $w$ agrees with the count for codimension $w$ by annihilators and similarity of each matrix to its transpose. Burnside's lemma gives $7364584243679544218573407218050341479292998$ orbits for $(d,w)=(9,4)$ and $1498334899932978171130744645779039562780$ for $(d,w)=(10,3)$. [Eick and O'Brien, Lemma 4.2](https://doi.org/10.1017/S1446788700001166)

## The other Frattini subgroups

Fix an isomorphism type of $E$. Up to change of basis of $V$, the potential outer action $\rho:V\to\operatorname{Out}(E)$ is determined by its elementary abelian image, and we may conjugate that image into one fixed Sylow $2$-subgroup. The order of this Sylow subgroup is at most $2^{\binom w2}$. In fact if $E$ has Frattini rank $a$, then the kernel of $\operatorname{Aut}(E)\to\mathrm{GL}(a,2)$ is a $2$-group of order at most $2^{a(w-a)}$ by counting images of generators. This gives a Sylow bound with exponent $a(w-a)+\binom a2\le\binom w2$. The number of elementary abelian subgroups of any group of order at most $2^u$ is bounded by

$$
B(u)=\sum_{r=0}^u{u\brack r}_2.
$$

Indeed an ordered basis of such a subgroup of rank $r$ is formed by choosing each element outside the span of its predecessors. There are at most $\prod_{i=0}^{r-1}(2^u-2^i)$ choices and each subgroup accounts for $\lvert\mathrm{GL}(r,2)\rvert$ bases.

For a fixed outer action, the number of extensions of $V$ by $E$ is at most $\lvert H^2(V,Z(E))\rvert$. We can count all such extensions without enforcing that the kernel is Frattini. Write $M=Z(E)$ with its induced action and use additive notation for $M$. The tensor product of the usual cyclic resolutions for the factors of $V$ gives free modules of ranks $d$ and $\binom{d+1}{2}$ in degrees one and two. In particular $H^2(V,M)$ has cardinality at most $\lvert M\rvert^{\binom{d+1}{2}}$. For a trivial action, the periodic differentials on cochains are zero or multiplication by two. The degree-two terms give $\lvert H^2(V,M)\rvert=2^{a\binom{d+1}{2}}$ for $a$ the rank of the finite abelian group $M$. Equivalently, this follows by the universal coefficient sequence and $H_2(V,\mathbb Z)=\bigwedge^2 V$. [Eilenberg and Mac Lane](https://doi.org/10.2307/1969174) · [Brown, Chapter IV](https://link.springer.com/book/10.1007/978-1-4684-9327-6)

For a nontrivial involution $x$ of $V$ acting on $M$, write $V=\langle x\rangle\times W$. The degree-two terms of the Lyndon–Hochschild–Serre spectral sequence and the same low-degree free module ranks for $W$ give

$$
\lvert H^2(V,M)\rvert
\le
\lvert M^x\rvert^{\binom d2}
\lvert H^1(\langle x\rangle,M)\rvert^{d-1}
\lvert H^2(\langle x\rangle,M)\rvert.
$$

Both cyclic cohomology factors have size $\lvert M^x\rvert/\lvert(1+x)M\rvert$, by the cyclic resolution and the first isomorphism theorem. Both have exponent two. [Brown, Chapters III and VII](https://link.springer.com/book/10.1007/978-1-4684-9327-6)

At $d=9$, $w=4$, apply this to the fourteen groups of order sixteen, of which five are abelian. For $E=C_2^4$, if the action is nontrivial, the fixed subgroup has order at most $2^3$ and the two cyclic cohomology factors have order at most $2^2$. The extension contribution is then at most $B(6)2^{126}$. For $E=C_4\times C_2^2$, the trivial action contributes at most $2^{135}$. The image generated by negation contributes at most another $2^{135}$, using $\lvert E^x\rvert=2^3$ and $\lvert(1+x)E\rvert=1$. For any other nontrivial image, choose an element acting by neither identity nor negation. Its fixed subgroup has order at most $2^3$, and the norm image has order at least two, so the contribution is at most $B(6)2^{126}$. The other three abelian groups have rank at most two, so each cyclic cohomology factor has order at most $2^2$, and each group contributes at most $B(6)2^{126}$, including trivial actions. For the nine nonabelian groups of order sixteen, the center has order at most four. The direct cochain bound gives the total $9B(6)2^{90}$.

At $d=10$, $w=3$, the noncentral elementary abelian case contributes at most $B(3)2^{100}$, by fixed subgroup order at most four and cyclic cohomology order at most two. The two non-elementary abelian groups have rank at most two, giving at most $2B(3)2^{110}$, by fixed subgroup order at most four in the nontrivial action case. The two nonabelian groups have center of order two and contribute at most $2B(3)2^{55}$ by the direct cochain bound. [Horn's group counts](https://groups.quendi.de/gap/grps.json)
