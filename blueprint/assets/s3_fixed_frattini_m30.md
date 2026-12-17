# Neither-normal groups with the Frattini subgroup fixed by order three

Take a group $G$ of order $6\cdot 2^n$ with neither Sylow subgroup
normal, with $P=O_2(G)$ and quotient $S_3$. Choose an order-three
lift $c$ and a transposition lift $b$ with $bcb^{-1}=c^{-1}$.
Write $\alpha,\beta$ for their conjugation actions on $P$.
Assume that $\alpha$ centralizes $\Phi(P)$. The
[integer computation](s3_fixed_frattini_m30.py) shows that this family
costs below $2^{-8}$ of the Higman lower bound on $g(2^m)$ at
$m=31$ and below $2^{-32}$ throughout $32\le m\le48$, where
$m=n+3$.

## Central product

Let $Q=C_P(\alpha)$ and $M=[P,\alpha]$. The fixed points on
$P/\Phi(P)$ lift to $Q$ by the coprime fixed-point lifting theorem.
The images of $M$ and $Q$ there are the moving and fixed parts,
which span the Frattini quotient. Since $M$ is normal in $P$,
this gives $P=QM$. Using $P=QM$ and that $\alpha$ fixes $Q$, the
elements $p^{-1}\alpha(p)$ are already elements of the analogous
form for $M$. Thus $[M,\alpha]=M$. In particular $\alpha$ has no
fixed summand on $M/\Phi(M)$, where the commutator action becomes
the linear map $\alpha-1$.

Every $p^{-1}\alpha(p)$ centralizes $\Phi(P)$, since $p$ and
$\alpha(p)$ induce the same conjugation there. Hence $M$ centralizes
$\Phi(P)$. For $q\in Q$, the map $m\mapsto[q,m]$ takes values in
$M\cap\Phi(P)$, central in $M$. It is a homomorphism and is unchanged
under $\alpha$ since both $q$ and all values are fixed. It vanishes
on $[M,\alpha]=M$. Thus $Q$ and $M$ commute. The kernel of
$M/\Phi(M)\to P/\Phi(P)$ is fixed by $\alpha$ and therefore zero,
since $\Phi(M)\le\Phi(P)$. If the moving dimension of $P/\Phi(P)$
is $2a$, then $d(M)=2a$ and $Q\cap M=\Phi(M)$. In particular
$|Q|=2^{n-2a}$. The hypothesis that neither Sylow subgroup is
normal gives $a\ge1$.

## The moving group and the marking

Choose $a$ elements of the form $x=p^{-1}\alpha(p)$ whose images
form a basis of $M/\Phi(M)$ over $\mathbb F_4$. Their pairs
$x,\alpha(x)$ generate $M$. The subgroup $\Phi(M)$ is central in
$M$ and fixed by $\alpha$. In each pair $x, y=\alpha(x)$ and
$z=\alpha^2(x)$, telescoping gives $xyz=1$ and all three squares
are equal to an element $t\in\Phi(M)$. Because $x^2$ is central,
$[x,y]^2=1$. Taking the square of $z=(xy)^{-1}$ in the class-two
group $M$ gives $t^3=[x,y]$ or its inverse, the same involution.
Consequently $t^2=1$. All chosen generator squares and all
commutators have order dividing two. It follows that $M$ has
central elementary abelian Frattini subgroup.

Put $u=\log_2|\Phi(M)|$. As $\alpha$ acts trivially on $\Phi(M)$,
it is a quotient of the fixed part of the universal square and
commutator module on $M/\Phi(M)$. This fixed part has dimension
$a^2$. Fix the canonical pair of linear actions on the moving
quotient, as in the earlier $S_3$ counts. The possible relation
kernels are bounded by the Gaussian coefficient $\binom{a^2}{u}_2$.
This ignores invariance under the transposition and counts all
order-three invariant quotients of the required dimension. Up
to conjugacy there is at most one lift of the chosen order-three
action by Schur-Zassenhaus in the inverse image of its linear
cyclic subgroup. The transposition acts on $M$ by an involution
because its square lies in $Q$ and $Q$ centralizes $M$. With the
induced linear action fixed, its lifts are determined by the
images of $2a$ generators mod the prescribed cosets, giving at
most $2^{2au}$ choices.

The subgroup $T=\langle Q,b\rangle$ has order $2^{n-2a+1}$,
with $Q$ of index two. Count $T$ and choose $Q$ as a marked
index-two subgroup. The injective identification of the elementary
group $\Phi(M)$ with its image in $Q$ has at most
$2^{(n-2a+1)u}$ choices. The resulting presentation is determined
by $T$, its index-two subgroup, $M$, the identification, and the
two action lifts on $M$. Indeed $Q$ commutes with $M$ and $c$,
and the nontrivial coset of $T/Q$ has the prescribed action on
$M$ and inverts $c$. The relations present the quotient of the
semidirect product of $M$ by $\langle c\rangle\rtimes T$ by the
normal diagonal subgroup identifying $\Phi(M)$ with its image in
$Q$. Every actual group in the family
arises this way. Extra choices that give no group of the required
order only increase the upper bound.

For $t=n-2a+1$ the computation counts the marked groups of order $2^t$
from the [rank bounds](ordinary_depth_defined_rank_bounds.md),
multiplying the count of rank $r$ by its $2^r-1$ index-two
subgroups. At $t<19$ it uses the elementary bound
$(t+1)2^{t^3/8}$ for all groups and the factor $2^t$ for the mark.
Since $u\le\min(a^2,n-2a)$, the total is bounded by the sum over
$a,u$ of these marked counts times $\binom{a^2}{u}_2 2^{(n+1)u}$.

The adjacent [rank table](s3_ordinary_rank_bounds_19_45.tsv) contains
the rows for exponents 19 through 45. It is the output of the
[ordinary rank generator](ordinary_depth_defined_rank_bounds.cpp) for
arguments `19 45`.
