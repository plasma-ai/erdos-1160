# Group counts with odd part twenty-seven

Let $g(n)$ count the isomorphism types of groups of order $n$. All groups
of order $27\cdot2^a$ are solvable by Burnside's theorem. Fix upper bounds
$k(b,d)$ on the numbers of 2-groups of order $2^b$ and Frattini rank $d$,
and a bound on $g(3\cdot2^a)$. The [program](cofactor_27_outer_census.py)
uses these bounds in the Sylow coset action, as in the
[Fitting subgroup proof](order_8192.md).
Write $K$ for the kernel, $\Gamma$ for the image and $A=F(\Gamma)$.
Then $|A|=27$ or $A=C_3^2$. In the latter case
$\Gamma=A\rtimes U$ with $U=\mathrm{SL}(2,3)$ or $\mathrm{GL}(2,3)$.

At $a=23$, the computation gives $g(27\cdot2^{23})<2^{1163}<H/2^{126}$,
where $H$ is the Higman lower bound at order $2^{28}$ with quotient
dimension 18 and central Frattini dimension 10. Use the rank counts
and quotient bound specified in the [original comparison](cofactor_27_m28.md).

```sh
python3 -B cofactor_27_outer_census.py
```

## Full Fitting subgroup

There are five possible isomorphism types for $A$. For each one, a
Sylow 2-subgroup of $\mathrm{Aut}(A)$ embeds in
$$B=(C_8\rtimes_3 C_2)\times C_2.$$
The automorphism action on $A/\Phi(A)$ has odd kernel. For rank two,
the nonzero multiplications and Frobenius of $\mathbb F_9$ give a
Sylow 2-subgroup of $\mathrm{GL}(2,3)$. Adjoin a scalar sign on a
third coordinate to obtain a Sylow 2-subgroup of $\mathrm{GL}(3,3)$.
Lower ranks embed by fixing the unused coordinates. Each complement
$T$ in $\Gamma=A\rtimes T$ acts faithfully on $A$, so it suffices to
count the subgroups of $B$.

The computation generates all 54 subgroups by adjoining one element to
each generated subgroup. For cyclic subgroups it selects one
generator and one relation. For subgroups with a cyclic index-two
subgroup it selects a generator of that subgroup, an element outside
it and the three usual power and conjugation relations. For $B$
itself, write its displayed generators as $x,y,z$, of orders eight,
two and two, with $yxy^{-1}=x^3$ and central $z$. Replacing $x$ by
$xy$ gives generator orders four, two and two, with the same six
relations. In the other cases, choose a basis modulo the Frattini
subgroup and use the bound $s(s+1)/2+s(j-s)$ on the number of
relations, with group order $2^j$ and rank $s$.

For a nontrivial action of $A$ on $V=K/\Phi(K)$, write $f$ and $t$
for the fixed and moving dimensions. Let $|K|=2^b$ and $d=f+t$.
A lift of a specified generator of $T$ to the normalizer of the
chosen $A$ induces a linear map whose order divides its original
order $o$ because its $o$th power acts on $K$ by an inner automorphism.
The fixed-space map therefore has at most $U(f,o)$ choices, where
$U(f,o)$ counts invertible matrices with Jordan blocks of size at
most $o$ in characteristic two. The earlier normalizer argument
bounds the choices for the moving map, lifted generators of $K$ and
relation values. For a marked generator tuple of orders $o_i$ and
$R$ relators, its contribution is bounded by
$$
\prod_i U(f,o_i)\cdot
2^{s(\lfloor t^2/2\rfloor+(f+\lfloor t/2\rfloor)(b-d))+R(b-t)}.
$$
Maximize over $2\le t\le d$, multiply by the rank count and the odd
action bound, then sum over ranks, quotient subgroup profiles and
the five possibilities for $A$. When $T=1$, the Sylow 2-subgroup is
normal. When the lifted $A$ centralizes $K$, the Sylow 3-subgroup is
normal. These two cases retain the earlier normal-Sylow counts.

## Proper Fitting subgroup acting nontrivially

Each image $U$ is transitive on the eight nonzero linear characters
of $A=C_3^2$ over $\mathbb F_4$. There are four Frobenius pairs,
each giving a simple $\mathbb F_2$-module of dimension two.
The lifts normalizing $A$ permute these isotypic components, so the
four moving multiplicities have a common value $r>0$. Thus $t=8r$,
the moving endomorphism dimension is $8r^2=t^2/8$, and the moving
summands need $4r=t/2$ marked lifts. The fixed-space restriction
can also use the actual orders of the generators below.

In $\mathrm{SL}(2,3)$ use
$$s=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
y=-\begin{pmatrix}1&1\\0&1\end{pmatrix}.$$
They generate because $y^4$ and its $s$-conjugate give elementary
transvections. They satisfy three relations
$s^4=1$, $s^2=y^3$ and $s^2=(sy)^3$. In the group defined by these
relations, the common square $s^2$ is central of order at most two.
Modulo it, the three conjugates of $s$ by powers of $y$ are
involutions whose product is one. They generate a normal subgroup
of order at most four. The quotient by that subgroup has order at
most three. The presentation therefore defines the matrix group.

In $\mathrm{GL}(2,3)$ adjoin the coordinate swap $u$, with
$u^2=1$, $usu=s^{-1}$ and $uyu=sy^{-1}s^{-1}$. The resulting
presentation gives a group of order at most 48 and surjects onto
$\mathrm{GL}(2,3)$. The matrix identity
$s=y^4((uyu)^4)^{-1}y^4$ expresses $s$ in the other generators.
Substituting removes $s$ and leaves six relators on $y,u$.

The action of the lift of $y$ on the fixed space has order dividing
six. For a matrix $M$ with $M^6=1$, the commuting factors $M^4,M^3$
have orders dividing three and two. For multiplicity $v$ of the
nontrivial simple constituent of $M^4$, its conjugacy class has size
$|\mathrm{GL}(f,2)|/(|\mathrm{GL}(f-2v,2)||\mathrm{GL}(v,4)|)$.
Within the centralizer count the involutions, including the identity,
in both factors by the same Jordan calculation. The other generator
has order four for the special linear group and two for the general
linear group. The bound now uses these fixed counts, the sharper
moving dimension $t^2/8$ per generator and the three or six relators.

## Proper Fitting subgroup acting trivially

If $A$ centralizes $K$ in its preimage, the lifted $A$ is normal in
$G$. Put $R=G/A$ and $U=G/(KA)$. Since $A\cap K=1$, the natural map
$$G\longrightarrow R\times_U (G/K)$$
is injective. The target has the same order as $G$. Moreover
$G/K\cong A\rtimes U$ is fixed. It suffices to count the surjections
$R\to U$ with a 2-group kernel.

Put $W=O_2(R)$ and fix an order-three element $x\in R$. The image of
$W$ must be $Q_8=O_2(U)$, since the preimage of $O_2(U)$ is a
2-group. Indeed, the action on the four lines maps $U$ onto $A_4$
or $S_4$, with kernel $\{I,-I\}$. The preimage of the normal Klein
four group lies in $\mathrm{SL}(2,3)$, where $-I$ is the only
involution. This preimage has order eight and its quotient by
$\{I,-I\}$ is the Klein four group, so it is $Q_8$. The quotients
$C_3$ and $S_3$ have trivial 2-core. The image of $x$ can be chosen
in at most 48 ways. Its
conjugation on $Q_8/Z(Q_8)$ is the nontrivial two-dimensional simple
module over $\mathbb F_2$. If the induced $C_3$-module on
$W/\Phi(W)$ has $f$ trivial and $v$ nontrivial simple summands,
there are at most $2^{2v}$ equivariant maps to $Q_8/Z(Q_8)$.
Two lifts giving the same map differ by an $x$-invariant homomorphism
from $W$ to $Z(Q_8)$. There are at most $2^f$ such homomorphisms.
Thus the images of $W$ can be specified in at most $2^{f+2v}\le 2^a$
ways. The quotient $R/W$ is $C_3$ or $S_3$, which determines $U$.
In the $S_3$ case one further marked generator has at most 48 images.
This gives the coefficient $48^2\cdot2^a$ multiplying $g(3\cdot2^a)$.
