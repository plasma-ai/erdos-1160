# Counting the neither-normal case at order 98304

At order $98304=3\cdot2^{15}$, the case with neither Sylow subgroup
normal has coset image $S_3$ and an order-$2^{14}$ kernel $P$.
The action of the odd subgroup on $P$ is nontrivial. These facts
follow as in the [order 12288 proof](order_12288.md). The count
below is $<2^{228}$.

## Recurrence

Write $2^n=|P|$, $d=d(P)$, $k=\log_2|P'|$, $c=\operatorname{cl}(P)$,
and $v=d(P'/\gamma_3(P))$. Let $2a\ge2$ be the dimension of the
nontrivial $C_3$ summand in $V=P/\Phi(P)$ and $f=d-2a$ the fixed
dimension. A transposition in $S_3$ acts on the fixed part of $V$
as an involution, with rank $j$ for its difference from the identity.
This rank is independent of the transposition. On the moving block,
the transposition is a semilinear involution over $\mathbb F_4$.

When $P'$ is nontrivial, the involutions of $\gamma_c(P)$ together
with the identity form a nonzero elementary abelian subgroup of
$Z(P)$. It is characteristic in $P$ and is a module for $S_3$.
Choose an irreducible submodule $L$ of dimension $\ell$. The two
possible types are the trivial one-dimensional module and the
two-dimensional module on $\mathbb F_4$ in which $C_3$ acts by
multiplication and a transposition acts by field conjugation.
Indeed every module splits into its $C_3$-fixed part and its
nontrivial part. On the fixed part, a transposition has a
nonzero fixed vector. On the nontrivial part, a semilinear
involution has a fixed basis, by the elementary argument in
the order 12288 proof.

Put $\bar G=G/L$ and $Q=P/L$. The order exponent $n$ and derived
order exponent $k$ both fall by $\ell$, while $d,a,j$ remain
unchanged. The class drops by at most one, since $L$ lies in the
last nonzero lower central term. If $c\ge3$, $v$ stays the same.
If $c=2$, $v$ can drop by at most $\ell$. The program takes every
quotient profile meeting these conditions and the admissibility
restrictions from the [order 49152 proof](order_49152.md).
Since $S_3$ has trivial normal 2-subgroup, $Q=O_2(\bar G)$ is
determined by $\bar G$. For a fixed $\bar G$ and $\ell$, count
extensions of $\bar G$ by the corresponding $L$ with
$|H^2(\bar G,L)|$. All data are allowed up to isomorphism, so
summing the bounds over profiles can only give an overcount.

For $n\le10$ or abelian $P$, use the earlier exact or upper
rank counts for $P$, count conjugacy classes of $C_3$ actions
by $|\mathrm{GL}(d,2)|_3$, and use the inversion-and-square
count at reflection rank $j$ from the order 12288 proof.

## The cohomology factor at each step

Write $E$ for the bound on $\dim H^2(Q,\mathbb F_2)$ from
the [tensor estimate](order_24576.md). For the extension
$Q\to\bar G\to S_3$, the Lyndon–Hochschild–Serre spectral
sequence gives an upper bound on the dimension of $H^2(\bar G,L)$
by the sum of the dimensions of
$$
(H^2(Q,\mathbb F_2)\otimes L)^{S_3},\qquad
H^1(S_3,H^1(Q,\mathbb F_2)\otimes L),\qquad H^2(S_3,L).
$$
The action of $Q$ on $L$ is trivial. Cohomology of $S_3$ in
characteristic two is cohomology of the transposition subgroup
on the $C_3$ invariants, since order three is invertible.

The inflation of $W=H^2(V,\mathbb F_2)=\operatorname{Sym}^2 V^*$
to $H^2(Q,\mathbb F_2)$ is equivariant and loses at most
$s=\log_2|\Phi(Q)|$ dimensions, by the transgression in the
five-term sequence. The fixed multiplicity of $W$ under
$C_3$ is $u_0=f(f+1)/2+a^2$ and its nontrivial simple
multiplicity is $u_1=fa+a(a+1)/2$.

For $L$ trivial, the loss in passing from $H^2(Q,\mathbb F_2)$
to its $S_3$ invariants is at least
$$
\max(0,2u_1+\rho-s),\qquad
\rho=j(f-j)+\binom a2.
$$
Here $\rho$ is the rank of the transposition minus the identity on
the $C_3$-fixed part of $W$. On the symmetric square of the fixed
linear block there are $j$ two-dimensional Jordan blocks and
$f-2j$ trivial blocks. The contribution is
$j+j(f-2j)+2\binom j2=j(f-j)$, by splitting the symmetric square
into individual blocks and pairwise tensor products. On the
remaining $a^2$ fixed quadratic dimensions, work over
$\mathbb F_4$ and use a fixed basis for the semilinear action.
The transposition swaps the two conjugate-eigenvalue factors
and acts by matrix transpose on their tensor product. This
contributes $\binom a2$. The nontrivial $C_3$ summand of $W$
contributes $2u_1$ to the loss before inflation. Killing a
subspace of dimension at most $s$ can decrease the sum of
this dimension and the reflection rank by at most $s$.
The cross terms $H^1$ and $H^2$ in the displayed spectral
sequence contribute $f-2j$ and $1$, respectively, by the
cyclic order-two cohomology formula. So the extension exponent
is at most $E-\max(0,2u_1+\rho-s)+f-2j+1$.

For $L$ the moving simple module, the second and third terms
vanish. Indeed $L^{C_3}=0$, and on
$(H^1(Q,\mathbb F_2)\otimes L)^{C_3}
 \cong \operatorname{Hom}_{C_3}(L^*,H^1(Q,\mathbb F_2))$
the transposition is a semilinear involution over $\mathbb F_4$.
It has fixed dimension exactly half its total $\mathbb F_2$
dimension, so its first cyclic cohomology vanishes. By the same
argument, the dimension of $(H^2(Q,\mathbb F_2)\otimes L)^{S_3}$
is half the $\mathbb F_2$ dimension of the moving $C_3$-summand
of $H^2(Q,\mathbb F_2)$. The inflation gives a fixed summand of
dimension at least $\max(0,u_0-s)$. Thus this extension exponent
is at most $\lfloor(E-\max(0,u_0-s))/2\rfloor$.

The [integer computation](s3_kernel_16384.py) applies these bounds
and sums over $d,a,j,k,c,v$. [Brown, Chapters III and VII](https://link.springer.com/book/10.1007/978-1-4684-9327-6)
