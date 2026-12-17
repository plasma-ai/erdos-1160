# Odd part three from comparison exponent 42

For every $m\ge42$, fewer than $g(2^m)/8$ groups of order below
$2^m$ have odd part three. Keep the
[large-kernel and relative comparisons](cofactor_three_cutoff_62.md).
For kernel exponents at most 56 the proof uses the
[ordinary depth rank bounds](ordinary_depth_fixed_multiplicity.md)
and sharpens the absolute weight when neither Sylow subgroup is normal.

Write $P=O_2(G)$ in the neither-normal case, $|P|=2^n$, $d=d(P)$,
and $w=n-d$. As in the
[extension count](s3_cofactor_three_weights.md#fixed-kernel-weights),
choose lifts $c,t$ of the generators of $S_3$ such that $c$ has order
three and $tct^{-1}=c^{-1}$. Write $\alpha,\beta$ for their actions
on $P$ and $y=t^2\in P$. These actions and $y$ determine the extension.
On $P/\Phi(P)$, write $f=d-2a$ for the fixed rank of $\alpha$,
so the moving rank is $2a$ with $a\ge1$.

## The number of order-three actions at each moving rank

Normalize $\alpha$ in one fixed Sylow 3-subgroup of
$\operatorname{Aut}(P)$. Its action on the Frattini quotient is
injective on that Sylow subgroup. Put $N=\lfloor d/2\rfloor$.
A Sylow 3-subgroup of $\operatorname{GL}(d,2)$ is given by
$C_3^N\rtimes R$ on $N$ binary planes, where $R$ is a Sylow 3-subgroup
of the permutations of the planes. Indeed its order equals
$3^{N+v_3(N!)}$, the 3-part of the linear group order. In odd rank
it fixes the final coordinate. After conjugating the image into
this Sylow subgroup, we can count its elements by moving rank.

An element of order dividing three has $k$ disjoint 3-cycles in
its permutation part. There are at most $N!/((N-3k)!3^k k!)$
choices of these cycles. On each cycle the three scalars have
product one, with nine choices, and they contribute moving rank
four. On the remaining planes, choose $v$ with a nontrivial
scalar and one of the two scalars on each. Thus an upper count
at $a=2k+v$ is the sum over $k,v$ of
$$\frac{N!}{(N-3k)!3^k k!}\,9^k \binom{N-3k}{v}2^v.$$
On a 3-cycle, conjugation by diagonal scalars makes all three
scalar factors trivial, because their product is one. Hence the
fixed binary rank is two on that cycle, giving the stated moving
rank. The [integer action count](s3_sylow_cycle_weights.py) sums
these bounds.

For fixed $a$, use the usual exact inversion and square-lift
weight at that moving rank. Before quotienting the lift choices, the fixed-block contribution sums
${f\brack j}_2{f-j\brack j}_2|\operatorname{GL}(j,2)|2^{f-j}$
over the square-zero difference rank $j$. On the moving block
the number of semilinear involutions is
$|\operatorname{GL}(a,4)|/|\operatorname{GL}(a,2)|$. Lifts of
$\beta$ and of $y$ cost at most $2^{(f+a+1)w}$ in total before
the refinement below. [Exact inversion formula](cohomology_12288.py)

## Changing the transposition lift

For fixed $P$ and $\alpha$, multiply the lift $t$ on the left by
$z\in C_P(\alpha)$. This preserves its inversion relation with $c$
and induces an action on admissible pairs $(\beta,y)$, taking them to
$(\operatorname{Inn}(z)\beta,z\beta(z)y)$. The presentation group
is unchanged under this action. The stabilizer requires $z$ central
and $z\beta(z)=1$. On the Frattini quotient this forces the vector
of $z$ to lie in the $\beta$-fixed part of the $\alpha$-fixed block,
of dimension $f-j$. The fibers in $C_P(\alpha)$ over all fixed vectors
have equal size, so each orbit of admissible pairs has size at least
$2^j$. This allows replacing $2^{f-j}$ by $2^{f-2j}$ in the
fixed-block sum. The argument applies inside each linear action stratum,
which is preserved by inner automorphisms of $P$.

## The moving rank two case

First suppose $a=1$ and $\alpha$ acts nontrivially on $\Phi(P)$.
Let $2^c=|C_{\Phi(P)}(\alpha)|$. Counting orbits on $\Phi(P)$
gives $2^{w-c}\equiv1\pmod3$, so $c\le w-2$. Each fixed
Frattini coset has a fixed lift, because it has power-of-two
size and its $\alpha$-orbits have lengths one or three. Choose
fixed lifts for the $f$ fixed generators of $P/\Phi(P)$. A
Frattini-kernel automorphism commuting with $\alpha$ sends each
such generator to another fixed lift, with at most $2^c$ choices.
Its image on a generator of the moving $\mathbb F_4$-line has
at most $2^w$ choices. These images determine the automorphism
because the $\alpha$-translates of the generators generate $P$.
Finally $y$ is fixed by $\alpha$, so its Frattini lift cost is
at most $2^c$. The factor $2^{(f+2)w}$ thus improves to
$2^{(f+1)c+w}$, saving at least $2(f+1)=2(d-1)$ bits.

Now suppose $a=1$ and $\alpha$ fixes $\Phi(P)$ pointwise. Put
$M=[P,\alpha]$ and $F=C_P(\alpha)$. The subgroup $M$ is normal
in $P$. Each coset of $M$ contains a fixed element by the
same orbit argument, giving $P=MF$. From this decomposition,
$[P,\alpha]=[M,\alpha]$ since $F$ is fixed and normalizes $M$.
Therefore $\alpha$ has no fixed subspace on $M/\Phi(M)$, and
$C_M(\alpha)=\Phi(M)$ because $\Phi(M)\le\Phi(P)$ is fixed.
Also $M\cap\Phi(P)=C_M(\alpha)$. Thus $M$ has rank two.

For $u\in\Phi(P)$ and $p\in P$, both $u$ and $u^p$ are fixed
by $\alpha$, so $u^p=u^{\alpha(p)}$. It follows that $M$
centralizes $\Phi(P)$. For $f\in F$, the map $m\mapsto[m,f]$
on $M$ is a homomorphism into $M\cap\Phi(P)$, central in $M$.
Its image is fixed by $\alpha$ and $f$ is fixed, so it vanishes
on $[M,\alpha]=M$. Therefore $F$ centralizes $M$ and
$P$ is the central product of $F$ and $M$ over $\Phi(M)$.
In particular $|F|=2^{n-2}$.

To see the possibilities for $M$, take $x,y=\alpha(x)$
generating it. The action cycles the three nonzero cosets of
its Frattini quotient. Thus $\alpha^2(x)=xy z$ for some
$z\in\Phi(M)$. The central squares $x^2,y^2,\alpha^2(x)^2$
are equal to some $A$. Write $c_0=[y,x]$, which has order at
most two because $x^2$ is central in $M$. The square identity
gives $A^2 c_0z^2=A$. The Frattini subgroup is generated by
$A$ and $c_0$, so modulo its squares it is generated by
$c_0$. It is therefore cyclic. If it is nontrivial, $c_0$
is an involution outside its squares, forcing order two.
Thus $M$ is elementary abelian of rank two or quaternion of
order eight, with the latter case having $x^2=y^2=c_0\ne1$.

There is at most one conjugacy type of $\alpha$ of order three
on each $M$. A conjugator in $\operatorname{Aut}(M)$ extends
on the central product because it fixes the cyclic amalgam.
For each $F$, the elementary case is a direct product, and
the quaternion case specifies a central involution of $F$.
The two labels together cost at most $1+|F|$ choices.
The action $\beta$ normalizes both $F$ and $M$, with at most
24 possibilities on $M$. On $F$ its linear action is an
involution because $\beta^2$ is conjugation by $y\in F$.
For rank $d_F$ and corank $w_F$ of $F$, the exact fixed-block
involution and square-lift sum bounds its action and value of
$y$ by
$$2^{(d_F+1)w_F}\sum_j{d_F\brack j}_2{d_F-j\brack j}_2
   |\operatorname{GL}(j,2)| 2^{d_F-2j}.$$
Here the same change of lift acts by $z\in F$ on the lower-rank
fixed-block data, preserving the action on $M$ because $F$ centralizes
it, and gives the same $2^j$ factor on $F/\Phi(F)$.
The computation applies this bound over all ranks at the smaller
kernel order $2^{n-2}$.

## Combining the finite counts

For $n\le56$ retain the original relative subtotals for normal
Sylow groups when $d\ge40$, $5w\le3d$, and for neither-normal
Sylow groups when $d\ge2w+5$. They apply over the enlarged
kernel ranges without changing their budgets. In the remaining
cells use the absolute weight $2^{d+1}$ for the normal cases,
and the refined weights above for the neither-normal cases.
The special central-product count can be included over all
ranks, even if a relative estimate already covers some of them.

For $m=42$, the exact Higman construction gives lower exponent
at least 4719. The finite rank bounds give a gap of at least
$23/4$ bits, so the absolute term is below $g(2^m)/32$.
The same geometric and relative fractions used below apply.

For $m=43$, the exact Higman construction gives lower exponent
at least 5084. The absolute finite sum lies below this by $17/4$
bits. This gives a fraction less than $7/128$, since
$7^4>2^{11}$. The geometric terms cost at most
$10\cdot2^{1-57}+2\cdot2^{-50}$. The relative normal argument gives
$1/192+2^{-27}+41\cdot2^{-33}$, and the relative neither-normal
cost is $4/63$. These fractions sum to less than $1/8$.

For $44\le m\le59$, the absolute sum is below $J(m)$ by at least
$2027/216$ bits. Every small kernel is included by $m=59$, and the
gap increases thereafter. This fits the original $1/64$ absolute
allowance. The [exact computation](cofactor_three_moving_frattini_42.py)
regenerates all finite rank rows and verifies both fractions.
