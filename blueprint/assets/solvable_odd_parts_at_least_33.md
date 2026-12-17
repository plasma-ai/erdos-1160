# Solvable mixed orders with odd part at least thirty-three

For every $26\le m\le64$, the number of solvable groups of order
$2^a h<2^m$ with $a\ge1$ and odd $h\ge33$ is less than
$7g(2^m)/16$. For $27\le m\le34$ the comparison gives the smaller
bound $g(2^m)/2048$. The large-odd-part comparison
covers the larger exponents.
[Comparison from exponent 65](solvable_large_middle_65.md)

The [exact computation](solvable_odd_parts_at_least_33.py) groups orders by
their odd parts up to 2047, using logarithmic shells above that
threshold. It uses the sharp rank bounds at exponents up to 26 and
the defining-commutator bounds at exponents 19 through 63. The
rank-independent bounds are the smaller of the earlier count and
the sum of the rank bounds. All sums are evaluated with the exact
mantissa routine of the previous [shell comparison](solvable_large_middle_65.md).

## Marked Sylow and kernel bounds

Let $P=O_2(G)$, $\Gamma=G/P$, and let $T$ be a Sylow $2$-subgroup of
$\Gamma$ of order $2^j$. Write $n=a-j$, $d=d(P)$, $S$ for a Sylow
$2$-subgroup of $G$, and $x=d(S)$. The earlier [rank and Hall-action
bounds](solvable_large_middle_65.md) allow at most
$2^{jx}$ markings $S\to T$ and restrict $x\le d+d(T)$.
The kernel-based comparison counts the odd Hall action up to
$\operatorname{Aut}(P)$, normalizing each successive Sylow action
when the odd Hall group has a Sylow tower.

Every squarefree solvable group $H$ has such a tower. Its
Fitting subgroup is cyclic and its quotient embeds into the
abelian automorphism group of that cyclic subgroup. The quotient
is squarefree abelian, hence cyclic. A tower first includes the
characteristic Sylow factors in the Fitting subgroup and then takes
preimages of the Sylow factors in the quotient. At other odd orders,
use a tower when Sylow's divisor and congruence constraints force a
normal Sylow group at every step. The general action bound applies
when neither test provides a tower.

In the marked Sylow count, the action of $\Gamma$ on
$P/\Phi(P)$ restricts to a fixed binary $T$-module. It is an
isomorphism type of direct summand of its induction from $T$
to $\Gamma$, by odd-index restriction. A nontrivial indecomposable
binary type has dimension at least two, because the only
one-dimensional binary representation is trivial. At most
$\lfloor hd/2\rfloor$ such types occur as summands of the
induced module. They can occur at most $\lfloor d/2\rfloor$
times in a summand of dimension $d$, and the number of trivial
factors follows from the dimension. Therefore their multiplicities
give at most $(3(h+1))^{d/2}$ full-module types by the binomial
bound. This is the half-binomial estimate in the
[nonsolvable shell proof](nonsolvable_small_odd_shells.md#joint-sylow-action-bound),
and its proof applies to any $\Gamma$ of odd Sylow index $h$.

Put $C=\frac12\log_2(3(h+1))$. The marked count over a fixed rank
then uses at most $2^{d(n+C)}$ choices for the linear action and
its outer lifts, by using the full linear group for conjugacy.
When applying the centralizer bound, put
$c_T=\dim H^2(T,\mathbb F_2)-d(T)$. The five-term sequence gives
at most $x+c_T$ coinvariants. The choices cost at most
$2^{d(n-d+x+c_T+C)}$ instead, since the $T$-module is generated
by lifts of a basis of its coinvariants. The two exponents can
be minimized before summing over $P$ and $S$ ranks. The
kernel-based count uses a presentation of $T$ and injects
restriction in $H^2$ to count extension classes.
[Marked Sylow and kernel proof](solvable_mixed_middle_110.md#splitting-by-the-frattini-rank-of-the-kernel)

## Smaller quotient censuses

At each fixed odd $h$ and $2$-exponent $j$, use the per-prime
solvable potential and the exact squarefree quotient census
from the earlier fixed-odd-part proof. The rank of $T$ is
bounded using the Sylow subgroups of the linear groups at
the odd prime factors of the Fitting subgroup of $\Gamma$.

For $h=p^e$ with $e\ge2$, let the Fitting subgroup have order
$p^f$ and rank $r$. The quotient $\Gamma/F$ embeds in
$\operatorname{Out}(F)$ and has trivial normal $p$-core,
since a normal $p$-subgroup would lift to a larger normal
odd subgroup of $\Gamma$. The kernel of the map from
$\operatorname{Out}(F)$ to $\operatorname{GL}(r,p)$ is a
$p$-group, so this quotient embeds in the linear group.
In particular its $p$-exponent $e-f$ is at most $r(r-1)/2$,
and $j$ is at most the linear $2$-valuation $J_r$.

For each $(f,r)$, the [elementary rank count](odd_order_comparison.md#a-bound-by-frattini-rank-for-prime-powers)
bounds $F$ choices by $p^{fr(f-r)/2}$. Count the subgroups
of $\operatorname{Out}(F)$ realizing $\Gamma/F$ by taking
one Sylow $2$-subgroup into a fixed ambient Sylow
and choosing at most $d(T)$ generators, costing at most
$2^{J_r d(T)}$ choices. If $j=J_r$, there is only one
possible ambient Sylow type up to conjugacy.
A Sylow $p$-subgroup of $\Gamma/F$ can be specified by
at most $e-f$ generator images in $\operatorname{Out}(F)$,
costing at most $p^{fr(e-f)}$. The two Sylow subgroups
generate $\Gamma/F$. For this quotient embedding the
outer action on $F$ is fixed. Restrict its extension
classes on $Z(F)$ to a Sylow $p$-subgroup and use a
polycyclic presentation there, giving at most
$p^{f(e-f)(e-f+1)/2}$ choices. Sum over $(f,r)$ and take
the better of this and the generic quotient count.

For $h=9q$ with $q\in\{5,7,11,13\}$, the Fitting subgroup
must contain the $q$-subgroup because the automorphism
groups of the possible $3$-groups have no factor of $q$.
It cannot have order $q$ since $\operatorname{Aut}(C_q)$
has $3$-valuation at most one. It is either the full odd
Hall subgroup, $C_9\times C_q$ or $C_3^2\times C_q$, or
$C_{3q}$ when $q\equiv1\pmod3$. The full Hall cases split,
with quotient a $2$-subgroup of the corresponding
automorphism group. Set $s=v_2(q-1)$. Its Sylow $2$-group
is respectively $C_2\times C_{2^s}$ or
$(C_8\rtimes C_2)\times C_{2^s}$, where the involution
acts on $C_8$ by cubing. For the proper case,
$\Gamma/F$ embeds into the abelian group
$\operatorname{Aut}(C_{3q})$ and has order $3\cdot2^j$.
For the fixed quotient action, the $q$-primary cohomology
in degree two vanishes by coprimality. The $3$-primary
part restricts injectively to $C_3$ and allows at most
three classes by recording the cube of a lift.
The computation enumerates all subgroups of the two displayed
Sylow $2$-groups by generated subsets. It obtains each
rank from the index of the subgroup generated by squares.
This yields the quotient counts and rank caps by $j$.

## Short quotient presentations and the odd normalizer

A subgroup of a group with a cyclic subgroup of index
two has a cyclic subgroup of index at most two. Such a
subgroup is cyclic or has a presentation with two
generators and three relations. For a subgroup of
$(C_8\rtimes C_2)\times C_{2^s}$, project onto the first
factor. The kernel is cyclic and central. A presentation
allows the cyclic power relation, at most three quotient
relations, and two centrality relations, so at most six
relations. For $s=1$ the projection is injective or the
group is a direct product with $C_2$. In the latter case
Künneth's formula gives $c_T\le3$ using the three-relation
bound for the metacyclic factor. For $s=2$, the six-relation
bound gives $c_T\le4$ at rank at least two, with $c_T=0$
for cyclic groups. The abelian quotients in the proper
Fitting case satisfy these bounds as well.

At $h=75$, the odd Fitting subgroup is full, of order 75,
or is $C_5^2$: a smaller $5$-part leaves a factor of five
in the quotient, which cannot embed in its automorphisms.
The proper cyclic order-25 case cannot leave a factor of
three. The Sylow $2$-subgroups of its possible automorphism
groups embed in $(C_4^2\rtimes C_2)\times C_2$.
Project to the swapping involution. The kernel of a subgroup
is abelian of rank at most three and has a presentation with
at most six relations. A lift of the involution adds at
most four relations, giving ten in all and $c_T\le8$ for
noncyclic groups.

At $h=81$, the Fitting order is 27 or 81 by the $3$-part
of its linear group. The Sylow $2$-subgroups embed in the
Sylow of $\operatorname{GL}(4,3)$, with base
$(C_8\rtimes C_2)^2$ and an involution swapping the two factors.
A subgroup of the base is an extension between metacyclic
groups, and admits at most ten relations by using their
presentations and four conjugation relations.
A lift of the swapping involution adds at most five,
giving fifteen and $c_T\le13$ for noncyclic groups.

For $h=9q$ as above, the odd Hall subgroup $H$ of $\Gamma$
is normal in each quotient: this holds for full Fitting
subgroups, and in the proper case take the preimage of
the odd Sylow subgroup of the abelian quotient $\Gamma/F$.
At $h=75,81$ apply the following argument to the normal
Fitting subgroup itself. For a normal odd subgroup $A$ of
$\Gamma$, a lift $A'$ complementary to $P$ in its preimage
has normalizer mapping onto $\Gamma$, by conjugacy of the
complements under $P$. Once the odd action is fixed, choose
lifts of the $T$ generators in this normalizer. Their
conjugation on $A'$ is prescribed, so the possible actions
on $P$ lie in cosets of the centralizer of the action of
$A'$ in $\operatorname{Aut}(P)$.

If the action of $A'$ is nontrivial it remains nontrivial
on the Frattini quotient. Let $v$ be its moving dimension,
so $v\ge2$. The binary linear centralizer has exponent at
most $(d-v)^2+v^2/2$. This follows from the dimensions
of the simple constituents and their endomorphism fields.
For $d\ge6$, the maximum over $2\le v\le d$ is
$(d-2)^2+2$. Thus the automorphism bound for each lift drops
from $2^{nd}$ to $2^{nd-4d+6}$, using the same Frattini
kernel bound as before. The actions with trivial $A'$
are counted separately, as follows.

When $A'=H'$ is the full odd Hall subgroup and acts
trivially on $P$, it is the unique complement in a direct
product, so it is normal in $G$. Count the extensions as
split extensions over $H'$. For $h=9q$, the Sylow
$q$-subgroup of $H'$ is normal by Sylow's theorem,
and the Sylow $3$-group has two possible types.
This gives at most two Hall types when $q\not\equiv1\pmod3$
and eighteen otherwise, by counting homomorphisms into
the $3$-part of $\operatorname{Aut}(C_q)$. The $2$-part of
$\operatorname{Aut}(H')$ is at most $2^{4+s}$.
Indeed a Sylow $2$-group of automorphisms fixes a Sylow
subgroup at each odd prime by parity of the Sylow set,
and restrictions embed this $2$-group in the product of
their automorphism groups.

At $h=75,81$ apply the same argument to the full
Fitting subgroup, when it acts trivially, using the
obvious product bounds on its automorphism group and
the elementary rank count for its possible types.
When the Fitting subgroup is proper and acts trivially,
its complement is normal in $G$ and the quotient has
odd part three. The number of types of the proper
Fitting subgroup at $h=75$ is one, its automorphism
group has order less than $2^9$, and its order is
less than $2^5$. At $h=81$ the corresponding bounds
are $2^7$, $2^{15}$ and $2^5$. For the quotient of
odd part three, choose the outer action on the proper
Fitting subgroup by specifying that of its Sylow
$2$-generators, normalized into a fixed Sylow
$2$-group of automorphisms, and one order-three
generator. Its cohomology restricts injectively to
that cyclic subgroup with at most the Fitting order
choices. A Sylow subgroup of the quotient has
rank $d$ in the normal Sylow cases and at most $d+1$
over an $S_3$ quotient kernel of rank $d$. The
[existing odd-part-three weights](s3_cofactor_three_weights.md)
then give the stated weighted sums in the computation.

## Reproduction

Generate the [defining-commutator rank rows](ordinary_depth_defined_rank_bounds.md)
at exponents 19 through 63. The small-kernel table uses
the [kernel bounds through exponent 24](prime_odd_parts_m27.md).
At exponent 25 the injection $P\mapsto P\times C_3$ bounds
the kernel count by the integer upper bound for the normal Sylow
count. [Odd-part-three comparison](cofactor_three_m27.md)
At exponent 26 the [normal Sylow bound](cofactor_three_m28.md)
is the unweighted count multiplied by the prescribed
odd-part-three weight for that rank. Divide each entry by
this weight, checking the remainder, before taking its
upper log. The least gaps after reserving $g(2^m)/16$
for each fixed-odd-part band are respectively
$103/12$, $1823/54$, and $1971/16$ bits.
Odd parts at least 2049 use the previous shell proof,
with the stronger pure kernel count, and contribute below
$g(2^m)/4$. The four fractions sum to $7/16$.
For $27\le m\le34$, the direct shell bound with the separate
$a=1,2$ estimates gives a gap greater than 44 bits for the
last band. The other bands have gaps greater than 12, 37,
and 127 bits before reserving a fraction. The sum is
therefore less than $g(2^m)/2048$.
[Direct shell and small even exponent bounds](middle_solvable_shells.md)

Run from the directory containing this file with Python 3
and a C++17 compiler.

These commands use [`verify_transition_rank_tables.py`](verify_transition_rank_tables.py), [`solvable_odd_parts_at_least_33.py`](solvable_odd_parts_at_least_33.py), [`solvable_odd_parts_17_19_21_23_29_31.py`](solvable_odd_parts_17_19_21_23_29_31.py), [`solvable_cofactor_27_uniform_lower.py`](solvable_cofactor_27_uniform_lower.py).

~~~sh
python3 -B verify_transition_rank_tables.py
python3 -B solvable_odd_parts_at_least_33.py
python3 -B solvable_odd_parts_17_19_21_23_29_31.py
python3 -B solvable_cofactor_27_uniform_lower.py
~~~
