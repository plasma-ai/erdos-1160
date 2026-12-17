# Rank-seven and rank-eight kernels of order 524288

For a group of order $3\cdot 2^{19}$ with a normal Sylow subgroup, the [normal Sylow count](order_8192.md) assigns each isomorphism type of rank-$d$ Sylow 2-subgroup a weight at most $2^d+|\mathrm{GL}(d,2)|_3$. The [integer computation](lower_ranks_524288.py) bounds the combined contributions for $d=7,8$ by $2^{495}$.

## Rank seven

Let $P$ be a rank-seven group of order $2^{19}$ with $|P'|\ge4$. Choose a subgroup of order two from the last nontrivial lower central term and quotient by it. Do this again for the resulting nonabelian group of order $2^{18}$. Both kernels lie in the Frattini subgroup, so all three groups have rank seven. The derived subgroup order decreases by exactly a factor of two at each step. In the reverse direction, the class stays the same or increases by one. If the child has class at least three, the kernel lies in its third lower central term and the first derived rank is unchanged. If the child has class two, the first derived rank stays the same or increases by one.

Write $(k,c,f)$ for the base-two logarithm of the derived order, the class, and the rank of the derived subgroup modulo the third lower central term. The [rank-seven argument at order $2^{18}$](rank_seven_262144.md) bounds the number of rank-seven quotient types of order $2^{17}$ and treats separately the profiles with $k=10$ and either $c\le3$ or $(c,f)=(4,2)$. These profiles have an abelian Frattini subgroup or a Frattini center of order 256. Along the permitted transitions above, the sum of the two cohomology exponents is at most 150 for these profiles and 146 for the other profiles. The computation computes both maxima using the [tensor bound](radical_tensor_32768.md). If $|P'|=2$, one lift of an abelian group of order $2^{18}$ supplies the bound. For a rank-seven abelian quotient the cohomology dimension is 28. The separate abelian contribution is the number of rank-seven partitions of 19.

In the quotient count at order $2^{17}$, the Frattini subgroup $E$ with elementary center of order 64 is an extension of a group $A$ of order 16 by $C_2^6$. The only rank-four group of order 16 is $C_2^4$, which has second mod-two cohomology dimension 10. For the remaining thirteen group types, the same tensor estimate bounds this dimension by 7. Indeed the maximum exponents for ranks one, two, and three at order 16 are respectively 1, 5, and 7. As in the rank-seven argument at order $2^{18}$, a linear map $H^2(A,C_2)^*\to C_2^6$ is classified up to change of basis on the target by its kernel. This gives at most

$$
\sum_{r=0}^6\left({10\brack r}_2+13{7\brack r}_2\right)
$$

types of $E$ with this center. The other Frattini cases use the same bounds as before.

## Rank eight

Every rank-eight group of order $2^{19}$ has a central order-two subgroup in its Frattini subgroup. Its quotient has rank eight and order $2^{18}$. The tensor estimate gives a maximum cohomology dimension of 86 over these quotients. The computation multiplies the [rank-eight kernel count at order $2^{18}$](rank_eight_262144.py) by $2^{86}$.

The rank-seven weighted bound has base-two logarithm 493.108654, and the rank-eight weighted bound has logarithm 492.392880. Their sum has logarithm 493.794709. All inequality checks in the computation use integers.

~~~sh
python3 -B lower_ranks_524288.py
~~~
