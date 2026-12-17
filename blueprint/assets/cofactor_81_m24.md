# Groups of order $81\cdot2^{17}$

All groups of this order are solvable by Burnside's two-prime theorem.
The [integer computation](cofactor_81_m24.py) gives $g(81\cdot2^{17})<2^{769}$.
Multiplying the exact upper bound by 256 still keeps it below the Higman
lower bound for $g(2^{24})$ with dimensions $(15,9)$.

Use the [previous Fitting count](cofactor_81_m23.md)
with Sylow 2-exponent seventeen. Write $A$ for the Fitting subgroup of
the Sylow coset image and $T$ for the quotient of that image by $A$.
The following changes affect only the terms where $A$ acts nontrivially
on the kernel.

## Fitting subgroup of order twenty-seven

If $|T|=12$, the rank-two and rank-three profiles for $A$ are possible.
Every group of order twelve has at most two generators by the
[order-twelve argument](cofactor_81_m22.md).
A solvable group of order twelve has a three-generator polycyclic
presentation with at most six relations. Adjoin two chosen generators
with defining relations, then eliminate the original three generators
using words in the chosen two. This gives two generators and at most
eight relations. Use these parameters in place of three and six.

## Elementary abelian Fitting subgroup of order eighty-one

Here $T$ is a 2-subgroup of $\mathrm{GL}(4,3)$. The multiplications by
$\mathbb F_9^\times$, together with the Frobenius involution, form a
subgroup $S=C_8\rtimes C_2$ of $\mathrm{GL}(2,3)$. On the sum of two
copies of the two-dimensional space, the block-diagonal $S\times S$
and the block swap generate a group $W$ of order $2^9$. Since this is
the 2-part of $|\mathrm{GL}(4,3)|$, we may conjugate $T$ into $W$.

The subgroup $B=C_8\times C_8$ is normal in $W$, and $W/B$ is the
order-eight dihedral group obtained by interchanging the two factors
of $C_2\times C_2$. The subgroup $T\cap B$ is at most two-generated,
by the classification of finite abelian groups. Each subgroup of
$W/B$ is at most two-generated. Generators of $T\cap B$ and lifts of
generators of the image show that $T$ is at most four-generated.
There are at most $|W|^4=512^4$ possible subgroups $T$ in $W$, by
choosing a generating tuple and padding it with identities.

For $|T|=2^j$ with $j\ge5$, use the
[rank-based presentation](order_8192.md).
Its bound $s(s+1)/2+s(j-s)$ increases with the rank $s\le j$, so
at rank at most four there are at most $4j-6$ relations. Replace the
previous parameters of $j$ generators and $j(j+1)/2$ relations by
four and $4j-6$ and replace $512^j$ possible subgroups by $512^4$.

Run from the directory containing this file.

```sh
python3 -B cofactor_81_m24.py
```
