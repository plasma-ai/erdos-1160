# Solvable groups of orders 147456 and 245760

The [integer computation](odd_cofactor_262144.py) bounds the solvable
groups of orders $9\cdot2^{14}$ and $15\cdot2^{14}$ by $2^{266}$
and $2^{260}$, respectively. For the former all groups are solvable
by Burnside's two-prime theorem. For the latter add the separate
[nonsolvable bound](nonsolvable_262144.md).

Let $G$ be solvable of order $2^b h$ for $h=9$ or $15$.
Let $\Gamma$ be its image on the cosets of a Sylow 2-subgroup,
with 2-group kernel $P$. The image has no nontrivial normal
2-subgroup, since the orbits of such a subgroup would have
equal sizes dividing both $h$ and a power of two. Its Fitting
subgroup $A$ is odd, so has order dividing $h$ and is abelian.
The Fitting centralizer property gives
$\Gamma/A\le\operatorname{Aut}(A)$.
The Fitting subgroup is nontrivial since $\Gamma$ is solvable
and nontrivial. If $h=9$ and $|A|=3$, the quotient would have
order divisible by three, while $|\operatorname{Aut}(C_3)|=2$.
If $h=15$ and $|A|=3$ or $5$, the complementary odd prime again
does not divide the automorphism group order. Thus $|A|=h$ and
$A$ is one of $C_9$, $C_3^2$, or $C_{15}$.
[The previous odd Fitting count](other_32768.md)

By Schur–Zassenhaus, $\Gamma=A\rtimes T$ for a 2-subgroup
$T\le\operatorname{Aut}(A)$. The inverse image of $A$ is
$M=P\rtimes A$. We use $A$ also for a chosen odd Hall
complement inside $M$. If the action $\alpha$ of $A$ on $P$
is trivial, $A$ is the unique odd Hall subgroup in $M$ and
is normal in $G$. This case is a semidirect product of $A$
by a Sylow 2-subgroup of order $2^b$. For each such group of
rank $d$, there are at most $|S|^d$ actions up to conjugacy,
where $S$ is a fixed Sylow 2-subgroup of $\operatorname{Aut}(A)$.

For the remaining cases set $|T|=2^j$ and $n=b-j$, so $|P|=2^n$.
Conjugate $T$ into a fixed Sylow 2-subgroup of
$\operatorname{Aut}(A)$ and enumerate every subgroup there.
To use character coordinates, we identify
$\operatorname{Aut}(A)$ with the automorphism group of its
character group by the contragredient isomorphism
$\varphi\mapsto(\chi\mapsto\chi\circ\varphi^{-1})$.
The program chooses the fixed Sylow group directly in these
dual coordinates. For cyclic $A$ it consists of multiplication
by the relevant units. For $C_3^2$ use multiplication by
$1+i$ and field conjugation on $\mathbb F_9$ with $i^2=-1$.
Their group has order sixteen, the 2-part of
$|\mathrm{GL}(2,3)|$, since $1+i$ has order eight and
the field conjugation has order two. Each possible $S$ has
a cyclic subgroup of index at most two. The same holds for
every subgroup $T$ by intersecting that cyclic subgroup
with $T$. A cyclic $T$ has a one-generator, one-relation
presentation. Otherwise choose $x$ generating a cyclic
index-two subgroup and $y$ outside, and use the three
relations specifying the order of $x$, the square of $y$,
and conjugation of $x$ by $y$.

To count the action of $A$ on a fixed $P$, choose representatives
up to conjugation by $\operatorname{Aut}(P)$. For each prime $p$
the $p$-part of the linear group on $P/\Phi(P)$ bounds the
order of a Sylow $p$-subgroup of $\operatorname{Aut}(P)$, since
its congruence kernel is a 2-group. Count each primary component
of $A$ by mapping its fixed generating tuple into a fixed
Sylow $p$-subgroup of the centralizer of the previously fixed
images. This gives at most
$\prod_{p\mid h}|\mathrm{GL}(d,2)|_p^{d(A_p)}$ actions,
where $A_p$ is the Sylow $p$-subgroup of $A$ and
$d=d(P)$. The nontrivial action on $P$ induces a nontrivial
action on $V=P/\Phi(P)$, again by the 2-group congruence kernel.

By the Frattini argument $G=M N_G(A)$. Because $N_G(A)$ projects
onto $T$ modulo $A$, and also contains $A$, choose lifts of
the indicated generators in $N_G(A)$ projecting to the
chosen elements of $T\le\Gamma$ itself. Fixing the action
$\alpha$, record the conjugation actions $\beta$ of these
lifts on $P$. Their actions on $A$ are already prescribed.
Each of the listed relators of $T$ evaluates to an element
of $P$ commuting with $A$, so record it too. These records
determine $G$, since they determine multiplication on the
cosets of $M$. If the action of $A$ on $V$ has fixed dimension
$f$, there are at most $2^{f+n-d}$ choices for each relator
value, by projecting to the $A$-fixed subspace of $V$.

The simple types in $V$ under $A$ correspond to Frobenius orbits
on its odd-order characters. The trivial type has multiplicity
$f$. A type whose orbit has length $e$ has endomorphism field
$\mathbb F_{2^e}$. A lift of a generator of $T$ intertwines
the action $\alpha$ with the prescribed automorphism of $A$.
Its action on $V$ therefore permutes the simple types.
Only profiles with matching multiplicities along each
cycle are possible. For each nontrivial type of multiplicity
$m$, the number of choices of an intertwining isomorphism
to its image type is $|\mathrm{GL}(m,2^e)|$. On the fixed
block the induced linear map has order dividing the order
of the generator of $T$, since that power of the lift lies
in $P$ and inner automorphisms act trivially on $V$.
In characteristic two this is the number of unipotent maps
whose Jordan blocks all have size at most that order.
The program sums their conjugacy class sizes from the usual
Jordan centralizer formula. If $m_i$ is the number of blocks
of size $i$ and $b_i$ the number of blocks of size at least
$i$, the centralizer order is
$2^{\sum_i b_i^2-\sum_i m_i^2}\prod_i|\mathrm{GL}(m_i,2)|$.
Indeed the endomorphism algebra of the corresponding
$\mathbb F_2[t]$-module has dimension $\sum_i b_i^2$ and
its quotient by the radical is the product of the matrix
algebras of sizes $m_i$.

Two lifts of an intertwiner with the same linear action
differ by an automorphism that commutes with $A$ and acts
trivially on $V$. One vector of $V$ from each simple copy,
together with all its $A$-translates, generates $V$. Their
chosen lifts and translates generate $P$ by Burnside's
basis theorem. Thus the lift count is at most
$2^{(n-d)\sum m}$ per generator, with the sum including
the trivial multiplicity. The computation maximizes the resulting
factor over the possible linear profiles for a fixed $d$,
multiplies by the earlier kernel bounds, and sums over $T$ and $d$.
