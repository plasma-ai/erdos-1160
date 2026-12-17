# Neither-normal groups with the derived subgroup fixed by order three

For a group $G$ of order $6\cdot 2^n$ with neither Sylow subgroup
normal, use the coset quotient $S_3$ and $P=O_2(G)$. Fix an order-three
lift $c$ and transposition lift $b$ with $bcb^{-1}=c^{-1}$. Write
$\alpha,\beta$ for their induced actions. In this note $\alpha$ is
assumed to fix $P'$ pointwise. The [integer computation](s3_fixed_derived_m30.py)
bounds this family below $2^{-8}$ of the Higman comparator at $m=31$
and below $2^{-32}$ throughout $32\le m\le48$, with $m=n+3$.

## Central product after quotienting by the derived subgroup

Let $Q=C_P(\alpha)$ and $M=[P,\alpha]$. The proof of the
[fixed-Frattini decomposition](s3_fixed_frattini_m30.md) applies
using $P'$ in place of $\Phi(P)$. The fixed points of $\alpha$ on
$P/P'$ lift to $Q$ by coprime fixed-point lifting. The moving part
is the image of $M$, so $Q$ and $M$ generate $P$ by their Frattini
images. Since $M$ is normal this gives $P=QM$. In particular
$[M,\alpha]=M$, because every element $p^{-1}\alpha(p)$ comes from
the $M$ component of $p$.

The generators $p^{-1}\alpha(p)$ centralize $P'$ since $p$ and
$\alpha(p)$ have equal conjugation action there. For $q\in Q$,
the map $m\mapsto[q,m]$ has values in $P'\cap M$ and is a
homomorphism since $M$ centralizes $P'$. It is unchanged by $\alpha$,
so it vanishes on $[M,\alpha]=M$. Hence $Q$ and $M$ commute,
and $M$ has class at most two. The action $\alpha-1$ on $M/M'$
is surjective by $[M,\alpha]=M$ and therefore has no fixed
points. The fixed group $P'\cap M$ is consequently contained in
$M'$. This proves $Q\cap M=P'\cap M=M'$ and identifies $M/M'$
with the moving part of $P/P'$.

## Marked moving groups

Put $A=M/M'$ and $B=M'$. Since $\alpha$ has order three and acts
without fixed points on the abelian group $A$, make $A$ a module
over $R=\mathbb Z_2[\omega]$ by letting $\omega$ act as $\alpha$.
Here $\omega^2+\omega+1=0$ and $R$ is the unramified quadratic
extension of $\mathbb Z_2$. Thus
$A=\prod_{i=1}^a R/2^{r_i}R$. Its order is $2^{2L}$ for
$L=\sum_i r_i$. The transposition is a semilinear involution
on $A$. For any $v\in A$ the fixed vectors
$v+\beta(v)$ and $\omega v+\bar\omega\beta(v)$ generate $v$ over
$R$, since $\bar\omega-\omega$ is a unit. Conversely, if
$x+\omega y=0$ for fixed vectors $x,y$, applying $\beta$ and
subtracting gives $(\omega-\bar\omega)y=0$. Therefore $x=y=0$.
This identifies $A$ with $R\otimes_{\mathbb Z_2}A^\beta$ and gives
one canonical marked action for the exponents $r_i$.

The central extension of $A$ by $B$ is given by a class in
$H^2(A,B)^{C_3}$ because $\alpha$ fixes $B$ and acts as prescribed
on $A$. The equivariant universal coefficient sequence has
kernel $\operatorname{Ext}^1_{\mathbb Z}(A,B)$ and quotient
$\operatorname{Hom}(\bigwedge^2 A,B)$. The kernel contributes
no invariant classes since $\alpha-1$ is an automorphism of $A$
and induces the same invertibility on the Ext term by additivity.
Invariants under $C_3$ are exact on finite abelian 2-groups.
Thus the number of invariant extension classes is
$|\operatorname{Hom}((\bigwedge^2 A)^{C_3},B)|$. The bracket map
onto $B$ shows that only quotients of the fixed exterior type
can occur.

The fixed exterior type has a cyclic factor of order $2^{r_i}$
for every $i$, from the exterior square of the rank-two summand
on which multiplication by $\omega$ has determinant one. For
each pair $i<j$ it has two cyclic factors of order
$2^{\min(r_i,r_j)}$. Indeed the tensor product of the two
$R$-summands is two copies of $R/2^{\min(r_i,r_j)}R$, by
$u\otimes v\mapsto(uv,u\bar v)$. The simultaneous action
of $\omega$ is nontrivial on the first copy and fixes the second.
The logarithm of the Hom count is therefore the sum of the
minima of cyclic exponents across the fixed exterior type and
$B$.

Up to conjugacy by the kernel on $A$, there is at most one
order-three lift to $M$, by Schur-Zassenhaus. The kernel is a
2-group since it acts trivially on the Frattini quotient.
The transposition lift, once its action on $A$ is fixed, is
determined by the images of $2a$ generators in their prescribed
cosets modulo $B$. Thus there are at most $2^{2a\log_2|B|}$
possibilities.

## The index-two subgroup

Choose $T=\langle Q,b\rangle$ of order $2^{n-2L+1}$, with its
marked index-two subgroup $Q$. The identification of $B$ in $Q$
is determined by the images of $d(B)$ generators and has at most
$2^{(n-2L+1)d(B)}$ choices. These data determine $G$ as the
quotient of the semidirect product by the normal diagonal
subgroup identifying $B$ with its image in $Q$.

The computation sums over $L$, the exponents $r_i$, and the possible
quotient types $B$ of the fixed exterior group, with
$\log_2|B|\le n-2L$. If $A$ is elementary, then the action on
$\Phi(P)/P'$ is trivial. Since $\alpha$ also fixes $P'$, its
order-three action fixes $\Phi(P)$. Use the sharper
fixed-Frattini computation for these terms.

From the directory containing this file, run

~~~sh
python3 -B s3_fixed_derived_m30.py
~~~
