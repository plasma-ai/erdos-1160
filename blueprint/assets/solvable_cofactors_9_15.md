# Solvable groups with odd part nine or fifteen

For every integer $m\ge99$, the cumulative number of solvable
groups of order below $2^m$ and odd part nine or fifteen is less
than $g(2^m)/32$. The estimate includes the groups with neither a
normal Sylow 2-subgroup nor a normal odd Hall subgroup. All groups
of odd part nine are solvable by Burnside's theorem.

## The quotient and its modules

Put $P=O_2(G)$ and $Q=G/P$. The Fitting subgroup $F$ of $Q$ is odd
and nontrivial. Any proper nontrivial possibility for its order is
three or five, whose automorphism groups have 2-power order. Since
the Fitting subgroup of a solvable group is self-centralizing,
such an $F$ would force $Q/F$ to have 2-power order and would leave
an impossible odd part. Thus $F$ is the full odd Hall subgroup of
$Q$, and $Q=F\rtimes T$ with faithful action of a Sylow 2-subgroup $T$.

For $F=C_9$, the group $T$ embeds in $C_2$. For $F=C_3^2$, a Sylow
2-subgroup of $\operatorname{GL}(2,3)$ is $C_8\rtimes C_2$, realized
by multiplication on $\mathbb F_9$ and the automorphism $x\mapsto x^3$.
For $F=C_{15}$, the group $T$ embeds in $C_4\times C_2$. The latter two
ambient 2-groups each have a cyclic subgroup of index two. The same
holds for any noncyclic subgroup by intersecting with that cyclic
subgroup. Consequently every $T$ has rank $d_T\le2$. A noncyclic one
has a presentation with three relations, for a generator $x$ of the
cyclic subgroup and a representative $y$ of the other coset. The
relations prescribe the order of $x$, the value of $y^2$, and the
conjugate $yxy^{-1}$. A cyclic $T$ has one generator and one relation.
For $j=\log_2|T|$ this gives $j\le4$ and
$\dim H^2(T,\mathbb F_2)\le d_T+1$. The relation count bounds
cohomology by assigning a central square or commutator residue to
each relator. The trivial group also satisfies the bound. There are
at most $2+16^2+8^2<512$ quotient types $Q$ over both odd parts,
since these subgroup images can be specified by at most two generators.

Fix a $d_0$-dimensional binary module for $T$. We bound the number
of equivalence classes of its extensions to a $Q$-module by
$(d_0+1)^8$. Decompose the full module into $F$-isotypic components.
Each orbit of nontrivial $F$ types is determined as a $Q$-module by
the component for one representative and the action of its
stabilizer $T_i$. For a simple binary $F$-type, its endomorphism
field is a finite field $k$, and the isotypic component is a
vector space over $k$. The group $T_i$ acts semilinearly. Let
$K_i$ be the kernel of its action on $k$.

For $F=C_9$ there are two nontrivial simple types, of degrees two
and six. Their fields come from the orders three and nine of the
characters. Each $K_i$ is trivial since the order-two automorphism
acts nontrivially on either field. For $F=C_3^2$, the four types
correspond to the four pairs of nonzero characters $\{\chi,-\chi\}$.
Their fields are $\mathbb F_4$. The stabilizer of a nonzero
character has order six in $\operatorname{GL}(2,3)$, so $K_i$ has
order at most two and $T_i$ has order at most four. For $F=C_{15}$,
the types of character orders three and five have $|K_i|\le4$
and $|K_i|\le2$ respectively. Each of the two types of character
order fifteen is faithful, so $K_i=1$. These claims follow by
taking characters modulo the Frobenius action and restricting a
unit modulo fifteen to units modulo three or five.

For each nontrivial $F$-type, $T_i$ is abelian and $K_i$ is cyclic. The $K_i$-module
is determined by the Jordan multiplicities of a generator, with
blocks of sizes at most $|K_i|$. For each such choice, the remaining
semilinear action of $T_i$ is unique up to conjugacy if it exists.
To see this, choose a representative $\tau\in T_i$ of a generator
of $T_i/K_i=\operatorname{Gal}(k/k_0)$ that acts as the Frobenius
of $k_0$. On the endomorphism algebra $E$ centralizing $K_i$,
conjugation by the first possible $\tau$ gives semilinear descent
of $E$ to $k_0$, since $\tau^{[k:k_0]}\in K_i$. Other choices of
$\tau$ differ by a cocycle with values in $E^\times$. The unit group
of the descended finite-dimensional algebra is connected, being
open in its underlying affine space. Lang's theorem makes the
cocycle a coboundary over $k$. In detail, a Lang solution over the
algebraic closure is fixed by the $[k:k_0]$-th Frobenius power by
the cocycle norm identity. Thus it is already defined over $k$.
[Lang, Algebraic Groups Over Finite Fields](https://doi.org/10.2307/2372673)

The sum of $|K_i|$ over the nontrivial orbit representatives is
at most eight in each case, giving $(d_0+1)^8$ possible nontrivial
parts. Their restriction to $T$ determines the type of the remaining
trivial $F$-component by Krull–Schmidt cancellation inside the
fixed $T$-module. This proves the asserted bound on module types.

## Counting above a fixed Sylow 2-subgroup

Fix a Sylow 2-subgroup $S$ of order $2^a$ and rank $d$.
For each quotient $Q$ above, mark the projection $S\to T$.
There are at most $2^{jd}$ marks, and each fixes the outer
action of $T$ on its kernel $P$. Write $d_0=d(P)$, and put
$u=\dim (P/\Phi(P))_T$, where the subscript denotes coinvariants.
The five-term cohomology sequence for $P\lhd S$ gives
$$d-d_T\le u\le d-d_T+\dim H^2(T,\mathbb F_2)\le d+1.$$
The linear actions of $Q$ at a fixed restriction to $T$ form
a single orbit under the centralizer of the $T$-action for
each full module type. The centralizer order is at most
$2^{u d_0}$, since a binary $T$-module is generated by lifts of
a basis of the coinvariants by Nakayama's lemma.

As in the [fixed-Sylow encoding](all_group_moderate_odd_part.md#a-fixed-sylow-encoding),
outer lifts of a fixed linear action while fixing the exact
outer $T$-action cost at most $2^{d_0(a-j-d_0)}$. Once the
outer action and the restriction to $T$ are marked, odd-index
restriction in $H^2$ leaves at most one extension class.
After summing quotient types, the fixed-Sylow multiplier is
at most two to the exponent
$$jd+d_0(u+a-j-d_0)+8\log_2(a+1)+9.$$
Since $u\le d+1$, the quadratic in $d_0$ is bounded by
$(a-j+d+1)^2/4$. For $d<a$, the expression
$jd+(a-j+d+1)^2/4$ is convex in $j$. Its value at $j=4$
minus its value at $j=0$ is $2(d-a+1)\le0$. It is therefore
at most $(a+d+1)^2/4$ for all $0\le j\le4$. If $d=a$,
use $u,d_0\le a-j$. The quadratic is at most $(a-j)^2$,
and $ja+(a-j)^2\le a^2$. This gives the absolute exponent

$$
C(a,d)=(a+d+1)^2/4+8\log_2(a+1)+9.
\tag{1}
$$

For the relative comparison we can include the factor $|A_S|$
with only a further $2d$ bits in (1). Here $A_S$ is the image
of $\operatorname{Aut}(S)$ on $S/\Phi(S)$. Work first on an orbit
of projection marks under $\operatorname{Aut}(S)$. The stabilizer
$U$ of one mark acts on $P/\Phi(P)$ with image $U_V$ in the
centralizer of the $T$-action. Its image $A_0$ in $A_S$ satisfies
$$|A_0|\le |U_V|2^{(d-d_T)d_T}.$$
Indeed an element of the kernel of the action on $P/\Phi(P)$
fixes the image of $P$ in $S/\Phi(S)$ pointwise and is trivial
on the quotient $T/\Phi(T)$. Such linear maps are shears with
at most the displayed number of choices. When counting the
linear actions of $Q$, use orbits under $U_V$ by changing the
identification of the marked Sylow subgroup. Each full module
type gives at most the centralizer index over $U_V$ orbits.
Multiplying the count by $|A_0|$ thus charges only the extra
shear factor, at most $2^{2d}$. Finally
$[A_S:A_0]\le[\operatorname{Aut}(S):U]$, the size of this mark
orbit. Summing over mark orbits costs at most the original
$2^{jd}$ raw marks. This proves the weight with the claimed
extra cost.

## The comparison at kernel exponents at least 265

Let $J(m)=2m^3/27-4m^2/9+2m/9-2$ be the Higman lower exponent.
For $a\ge265$ we use $\log_2(a+1)\le a/16$.

For $d\le a/2$, (1) is at most $(3/5)a^2$. For the saturated
and binary endpoint groups, the [low-rank bound](low_rank_saturated.md)
gives an unweighted exponent at most $2a^3/27-4a^2/9-1$.
Thus their count after multiplication is at most
$2^{J(a+4)-a}$. For strict nonsaturation use the
[ordinary low-rank proof](low_rank_strict_nonsaturation.md).
At $x=d/a\le1/2$, the leading cubic exponent is at most $a^3/16$.
The map and lifting error together is at most
$(105/64)a^2+16a$, from maximizing
$4x-2x^2+9(1-x)^2/16$ at $x=1/2$. The power arrays and metadata
add at most $(1/2+1/10)a^2$. Including the multiplier $(3/5)a^2$,
the total exponent is below $2a^3/27$, hence below $J(a+4)-a$.

For $a/2\le d\le9a/16$, let $W=2^{ad-d^2/2+13}$.
The [ordinary low-rank proof](low_rank_strict_nonsaturation.md)
and the [saturated and endpoint bound](low_rank_saturated.md) each
give a weighted exponent at most $J(a+3)-a$ with this $W$.
For the second estimate, use $ad-d^2/2\le55a^2/128$ in its
unweighted exponent. The excess of $C(a,d)$ over $\log_2 W$
has quadratic coefficient
$1/4-x/2+3x^2/4\le211/1024$ on $1/2\le x=d/a\le9/16$.
Using the logarithm bound, its full exponent is at most
$$
211a^2/1024+41a/32-15/4.
$$
This is below $J(a+4)-J(a+3)=(2/9)a^2+(2/3)a-4/27$.
Check the difference at $a=265$ and note that it increases.
This gives the same exponent comparison at $J(a+4)-a$.
Abelian Sylow groups of low rank obey it using at most $2^a$
types and (1).

When $d>9a/16$, we have $d\ge150$ and $w=a-d<7d/9$.
The [Frattini extension comparison](frattini_extension_comparison.md)
with four central dimensions assigns weight at least
$|A_S|^{-1}2^{4(D-2w-4)}$ to order $2^{a+4}$, where
$D=d(d+1)/2$. This applies since $D\ge2w+4$.
Use $a<16d/9$ in the source multiplier $C(a,d)+2d$.
The logarithmic gain is at least
$$
\frac{23d^2}{324}-\frac{137d}{18}
-8\log_2(16d/9+1)-\frac{101}{4}.
$$
For $d\ge150$, the logarithm is at most $3d/50$, by checking
at $150$ and using the decrease of $\log(1+x)/x$ for $x>0$.
The resulting quadratic bound is greater than $d$ at $150$
and increases faster than $d$ thereafter. Sum over at most
$d+1$ values of $a$ at each rank. The resulting weight
relative to $g(2^m)$ is at most $\sum_{d\ge150}(d+1)2^{-d}$.

In all cases $a+4\le m$ when an order of odd part nine or
fifteen occurs below $2^m$. The five low-rank geometric
contributions cost at most $5\cdot2^{1-265}g(2^m)$ after
summing over $a$. Together with the high-rank sum they
cost less than $g(2^m)/128$.

## The smaller Sylow orders

For $a\le264$ and each rank $d$, first check whether $d\ge20$,
$a\le2d$, $D\ge2w+4$, and the relative gain
$4(D-2w-4)-C(a,d)-2d$ is at least $d$. In this test round
$\log_2(a+1)$ up to its integer ceiling. The qualifying
ranks contribute at most $\sum_{d\ge20}(d+1)2^{-d}$,
which is less than $1/128$ of $g(2^m)$ by the same
Frattini comparison.

For the remaining ranks, multiply the absolute bound in (1)
by the smaller of the [finite kernel bound](middle_solvable_shells.md)
and the [elementary fixed-rank bound](odd_order_comparison.md#a-bound-by-frattini-rank-for-prime-powers).
Sum over ranks and $a+4\le m$. The
[rational computation](solvable_cofactors_9_15.py) uses upward
rounding and the exact mantissas from the finite shell count.
The sum is below $g(2^m)/64$ for $99\le m\le268$, with
least gap $673/8$ bits relative to the Higman exponent. The command `python3 -B assets/pointwise_cutoff_331.py | diff -u pointwise_cutoff_331.log -` from `blueprint/` checks this gap.
Once all $a\le264$ are included at $m=268$, the same
bound follows for larger $m$ by monotonicity.
The finite absolute, finite relative and uniform fractions
sum to less than $1/32$. [Recorded output](../pointwise_cutoff_331.log)
