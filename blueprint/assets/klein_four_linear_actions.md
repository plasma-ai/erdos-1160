# Joint linear actions of the Klein four-group

Let $I+X$ and $I+Y$ be commuting linear involutions on an
$f$-dimensional binary space. The involutions may be the identity.
The relations $X^2=Y^2=0$ and $XY=YX$ make the space a module over
$A=\mathbb F_2[x,y]/(x^2,y^2)$. Write $Z_n$ for the number
of its actions on a prescribed $n$-dimensional binary space for
which $xy=0$. Then the number of ordered pairs of commuting
involutions is at most
$$
\sum_{0\le q\le\lfloor f/4\rfloor}
\frac{|\mathrm{GL}(f,2)|\,Z_{f-4q}}
     {|\mathrm{GL}(q,2)|\,|\mathrm{GL}(f-4q,2)|\,
      2^{3q^2+2q(f-4q)}}.
$$

## Removing regular summands

The pairing on $A$ given by taking the coefficient of $xy$ in
the product of two elements is nondegenerate. Thus $A$ is isomorphic
to its linear dual as an $A$-module. The latter is injective, since
the functor of taking $A$-homomorphisms into it is isomorphic to
taking the ordinary linear dual. If a vector $v$ has $xyv\ne0$,
then $v,xv,yv,xyv$ are linearly independent, as can be seen by
applying $xy$, then $x$ and $y$ to a proposed relation. The regular
submodule they generate therefore splits. Iteration gives a
decomposition $A^q\oplus M$ with $xyM=0$.

Put $n=\dim M=f-4q$. On $M$, the joint image
$R=\operatorname{im}X+\operatorname{im}Y$ lies inside
$K=\ker X\cap\ker Y$. If $R,K$ have dimensions $r,k$, choose
the flag in $\binom{n}{k}_2\binom{k}{r}_2$ ways. Let $u=n-k$.
The two maps $M/K\to R$ have joint kernel zero and joint image
span $R$. If their images are confined to a prescribed subspace
of dimension $s$, the joint kernel is zero precisely when the
combined map to its doubled space is injective. This gives
$\prod_{i=0}^{u-1}(2^{2s}-2^i)$ choices. Möbius inversion on the
subspaces of $R$ gives the exact sum
$$
Z_n=\sum_{0\le r\le k\le n}
\binom{n}{k}_2\binom{k}{r}_2
\sum_{s=0}^{r}\binom{r}{s}_2
(-1)^{r-s}2^{\binom{r-s}{2}}\prod_{i=0}^{n-k-1}(2^{2s}-2^i).
$$
For an upper bound, the inner sum is at most $2^{2r(n-k)}$.

## Passing to a prescribed basis in dimension $f$

For a fixed isomorphism type of $M$, the automorphism group of
$A^q\oplus M$ has order at least
$$
|\operatorname{Aut}_A(A^q)|\,|\operatorname{Aut}_A(M)|\,2^{2qn}.
$$
The last factor comes from multiplying the upper and lower
block-unipotent matrices with the independent diagonal automorphisms.
Write the product in upper, diagonal, lower order and denote its blocks
by $B_{ij}$. The second diagonal automorphism is $B_{22}$. The upper
and lower off-diagonal entries are $B_{12}B_{22}^{-1}$ and
$B_{22}^{-1}B_{21}$, respectively. The first diagonal automorphism is
$B_{11}-B_{12}B_{22}^{-1}B_{21}$. Thus the product determines all four
choices. Both spaces of off-diagonal
homomorphisms have dimension $qn$, using $A\simeq A^\vee$ in
one direction. The order of $\operatorname{Aut}_A(A^q)$ is
$2^{3q^2}|\mathrm{GL}(q,2)|$ by reduction modulo the radical
$(x,y)$, which has dimension three. The basis changes in dimension
$f$ give at most $|\mathrm{GL}(f,2)|$ divided by this lower bound.
Sum over the isomorphism types of $M$, using
$$
\sum_{[M]\,:\, xyM=0} \frac{1}{|\operatorname{Aut}_A(M)|}
\le \frac{Z_n}{|\mathrm{GL}(n,2)|}.
$$
Finally sum over $q$.

## Size

The exponent in the flag bound before Gaussian factors is
$(2r+k)n-r^2-k^2-rk$. If $r\ge n/3$ it is largest at
$k=r$ and is at most $3n^2/4$. If $r<n/3$, its real maximum
over $k\ge r$ is at $k=(n-r)/2$ and is at most $2n^2/3$.
The Gaussian prefactors are bounded by absolute constants.
The exponent of the quotient for fixed $q$ is thus at most
$12q^2+6qn+3n^2/4=3f^2/4$, up to logarithmic terms from the
sums and constant factors.
