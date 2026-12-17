# Nonsolvable small odd parts from exponent 26

For $26\le m\le48$, the number of nonsolvable groups of order
below $2^m$ whose odd part $h$ is below $1024$ and outside
$\{15,21,45,63\}$ is less than $2^{-13}g(2^m)$.

Use the [small odd-part computation](nonsolvable_small_odd_shells.md)
with the following quotient, cohomology and linear action bounds
for $h=75$ and 105.

## The quotients for odd parts 75 and 105

Let $Q=G/O_2(G)$ and let $R$ be its solvable radical. The
catalogue gives $Q/R\in\{A_5,S_5\}$ when $h=75$, and adds
$\operatorname{PSL}_2(7),\operatorname{PGL}_2(7)$ when $h=105$.
For each of these candidates, its odd part divides $h$ with
prime quotient $p\in\{5,7\}$. Since $O_2(R)=1$, the Fitting
subgroup $F$ of $R$ is $C_p$. Conjugation embeds $R/F$ into
$\operatorname{Aut}(F)$. Write $|R/F|=2^u$, with
$0\le u\le v_2(p-1)$.

The quotient $Q/F$ embeds into
$Q/R\times\operatorname{Aut}(F)$ by projection and conjugation.
Its kernel over $Q/R$ is the fixed cyclic subgroup of order
$2^u$ in the second factor. The image is the inverse image of
the graph of a homomorphism
$$
Q/R\longrightarrow \operatorname{Aut}(F)/C_{2^u}.
$$
There is at most one homomorphism when $Q/R$ is perfect or
$u=v_2(p-1)$. There are at most two in the remaining cases since
$S_5$ and $\operatorname{PGL}_2(7)$ have abelianization $C_2$.

The extension by $F$ splits in every case. For $h=105$, its
kernel order $p$ is coprime to the quotient order. For $h=75$,
the embedded group $Q/F$ contains $A_5\times1$: the homomorphism
to the cyclic quotient of $\operatorname{Aut}(F)$ is trivial on
$A_5$. This subgroup has a Sylow 5-subgroup $X$ of $Q/F$ and an
element inverting $X$ and centralizing $F$. The action of this
element on $H^2(X,F)$ is inversion, as can be seen from the
fifth-power extension parameter. The restriction of any class in
$H^2(Q/F,F)$ lies in the invariant subspace, which is zero since
$X\cong F\cong C_5$. Restriction to $X$ is injective by the
restriction and transfer identity, so $H^2(Q/F,F)=0$.

The image in the product determines the action on $F$, so each
homomorphism above counts at most one isomorphism type of $Q$.
For $h=75$, the upper multiplicities for $v_2(|Q|)$ from two to
five are $(1,3,3,1)$. For $h=105$, the upper multiplicities for
exponents two to six are $(1,4,4,3,1)$.

## Cohomology of the Sylow subgroup

The Sylow 2-subgroups of the four choices of $Q/R$ are $C_2^2$,
$D_8$, $D_8$ and $D_{16}$, respectively, where the subscripts
are the group orders. For the two projective groups, use the
order-eight nonsplit torus $\mathbb F_{49}^{\times}/\mathbb F_7^{\times}$
and the Frobenius of $\mathbb F_{49}/\mathbb F_7$ inverting it.
The determinant square-class map is nontrivial on the torus by
surjectivity of the norm. Thus its kernel in this dihedral
subgroup is dihedral of order eight.

A Sylow 2-subgroup $T$ of $Q$ is isomorphic to one of $Q/F$, so
it is an extension of the indicated subgroup of $Q/R$ by a
central cyclic group of order $2^u$. Each of the four base types
has a two-generator, three-relator presentation. If $u>0$, use
one further generator, prescribe its order and commutativity
with both lifts, and lift the original three relators to powers
of the new generator. This gives three generators and six relators.

For a presentation with $k$ generators and $r$ relators, a
central extension by $C_2$ is determined by its $r$ relator
values on chosen lifts. Changing those lifts alters the vector
by the image of the relator exponent-sum matrix over
$\mathbb F_2$, of rank $k-d(T)$. Thus
$\dim H^2(T,\mathbb F_2)-d(T)\le r-k$. The two presentations
just described give an upper bound of one if $u=0$ and three
otherwise. Substitute this bound for $j(j-1)/2$ in the
fixed-Sylow exponent, recording it separately for each family.

## Two-dimensional summands and invertible commuting maps

Every homomorphism $Q\to\operatorname{GL}(2,2)$ kills $F$,
since $|F|$ is five or seven and $|\operatorname{GL}(2,2)|=6$.
Write $L$ for the simple socle of $Q/R$. The subgroup
$L\times1$ lies in the product image of $Q/F$, and its image in
$\operatorname{GL}(2,2)$ is trivial by simplicity. The quotient by $L\times1$
embeds in $C_2\times\operatorname{Aut}(F)$. It is a 2-group,
since the kernel over $Q/R$ is a 2-group and $Q/R$ has index
at most two over $L$. Thus it is abelian of rank at most two.
There are at most three nontrivial homomorphisms to $C_2$, and
every subgroup of order two in $\operatorname{GL}(2,2)$ is
conjugate. It follows that there are at most three nontrivial
two-dimensional $Q$-module types up to isomorphism.

Write $d_0$ for the dimension of $V=P/\Phi(P)$ in the
fixed-Sylow encoding, where $P=O_2(G)$. The induced module of
dimension $hd_0$ contains at most $M=\lfloor hd_0/3\rfloor$
types of indecomposable summands of dimension at least three.
An ambient action with $z$ two-dimensional summands chooses
their multiset in at most $\binom{z+2}{2}$ ways. It also chooses
at most $r_z=\lfloor(d_0-2z)/3\rfloor$ summands of dimension
at least three, with multiplicity. The trivial multiplicity
is determined by the dimension. The module type count is at most
$$
\sum_{z=0}^{\lfloor d_0/2\rfloor}\binom{z+2}{2}\binom{M+r_z}{r_z}.
$$
The generic multiset count remains available when smaller.

If the $T$-coinvariants of $V$ have dimension $q$, choose
$q$ module generators lifting a basis of the coinvariants.
An invertible commuting map induces an invertible map on the
coinvariants, with at most $2^{d_0-q}$ lifts of the image of
each generator. Thus the centralizer size is at most
$|\operatorname{GL}(q,2)|2^{q(d_0-q)}$. This expression is
nondecreasing for $0\le q\le d_0$, as each successive ratio
is $2^{d_0}(1-2^{-q-1})\ge1$ when $d_0\ge1$. Use the smaller
of $d_0$ and the cohomology bound for $q$.

For each possible $d_0$, multiply the two new counts by the
outer lift allowance $2^{d_0(n-d_0)}$ from the original
encoding, for $n=a-j$. Maximize over $d_0$ and multiply by
the projection allowance $2^{jd}$.

## Exact comparison

The [program](nonsolvable_small_odd_refinement.py) sums the new
upper bounds and all remaining small odd parts on the original
sixteenth-bit grid. The least gap from the integer Higman
exponent is $107/8$ bits over $26\le m\le48$. The gaps at
$m=26,27,28,29$ are $223/16$, $333/16$, $189/8$ and $137/8$ bits,
respectively. Compile the original rank generator and pipe its
output through this computation.

These commands use [`nonsolvable_cofactor_twenty_one_ranks.cpp`](nonsolvable_cofactor_twenty_one_ranks.cpp).

```sh
c++ -std=c++17 -O3 -I . nonsolvable_cofactor_twenty_one_ranks.cpp -o ./nonsolvable_small_odd_ranks
./nonsolvable_small_odd_ranks 41 | python3 -B nonsolvable_small_odd_refinement.py
```
