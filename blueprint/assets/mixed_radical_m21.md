# Nonsolvable bounds at three mixed-radical orders

The [integer computation](mixed_radical_m21.py) gives the following upper
bounds on the number of nonsolvable groups up to isomorphism.

| Group order | Quotients by the solvable radical | Upper bound |
| ---: | --- | ---: |
| 1228800 | $A_5$, $S_5$ | $2^{474}$ |
| 1474560 | $A_5$, $S_5$, $A_6$ and its four proper almost simple overgroups | $2^{460}$ |
| 2064384 | $L_2(7)$, $\operatorname{PGL}_2(7)$, $L_2(8)$ | $2^{448}$ |

All three inequalities are strict. In each row, the simple group
orders that divide the group order and the possible outer indices
give the displayed list. No product of two simple group orders divides
any of these orders, so each radical-free quotient is almost simple.
The outer groups of $A_5$, $A_6$, $L_2(7)$ and $L_2(8)$ have orders
$2$, $4$, $2$ and $3$, respectively. The outer group of $A_6$ is
elementary abelian, so it has three subgroups of order two.
[Breuer's simple groups by order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

## Counting extensions of the solvable radical

Fix the isomorphism type of the solvable radical $R$ and a quotient
$Q$ with a two-generator presentation on $u$ relators. Put
$r=|R|$ and let $b$ be the number of prime factors of $r$, counted
with multiplicity. At most $b$ generators suffice for $R$. Add one
generator outside the generated subgroup at each step. The indices
of these proper inclusions multiply to $r$, so there are at most $b$
of them. Thus $|\operatorname{Aut}(R)|\le r^b$.

Choose lifts of the two quotient generators. They induce two
conjugations on $R$ and give $u$ relator values in $R$. Those data
determine the extension up to isomorphism. Indeed, introduce the
lifts as new generators of a presentation of $R$, prescribe their
conjugations on its generators, and adjoin the quotient relators
with their recorded values. The resulting presentation has a
normal image of $R$ and quotient $Q$, so the group it presents has
order at most $r|Q|$. It surjects onto the given extension of order
$r|Q|$. Hence the unmarked extension factor is at most $r^{2b+u}$.

In the marked cases the quotient presentation has a generator of
prime order $p$ with its $p$th power as a relator. The kernel order
has form $r=2^a q$ with $q$ odd prime and $p\nmid 2q(q-1)$.
Schur-Zassenhaus gives a lift of the marked generator of order $p$,
so its own power relator value is fixed. A Sylow $p$-subgroup of
$\operatorname{Aut}(R)$ preserves a Sylow 2-subgroup $P$ and a
Sylow $q$-subgroup $C_q$, since their numbers divide $q$ and
$2^a$. It fixes $C_q$ pointwise by $p\nmid q-1$. The subgroups
$P$ and $C_q$ generate $R$, so restriction to $P$ is injective on
this automorphism subgroup. The kernel of the action of
$\operatorname{Aut}(P)$ on its Frattini quotient is a 2-group.
Thus the Sylow $p$-subgroup has order at most
$|\operatorname{GL}(a,2)|_p$, where the subscript denotes the
$p$-part. By changing the identification of the kernel with
$R$, the conjugation of the marked lift may be taken in a fixed
Sylow $p$-subgroup of $\operatorname{Aut}(R)$. We obtain the
extension factor
$$
|\operatorname{GL}(a,2)|_p\,r^{b+u-1}.
$$
This is the [earlier marked-generator argument](nonsolvable_131072.md).

## Presentations and arithmetic

At $1228800$ use an order-three generator for $A_5$ and count
both generators of $S_5$ without marking. At $1474560$ mark an
order-five generator for $A_5$ and $S_5$. In each case this may be
the product of the displayed ATLAS generators, replacing one of
them. Substituting the corresponding word preserves the number
of relators and makes the product's power relation a power
relation on the new generator. The presentations of $A_6$ and
its overgroups have at most five relators on two generators.
[ATLAS presentations for $A_5$ and $S_5$](https://brauer.maths.qmul.ac.uk/Atlas/alt/A5/A5.html#pres) ·
[ATLAS presentations for $A_6$ and its overgroups](https://brauer.maths.qmul.ac.uk/Atlas/alt/A6/A6.html#pres)

At $2064384$ replace one standard generator of $L_2(7)$ by the
product of order seven and use it as the marked generator. The
presentations for $L_2(7)$, $\operatorname{PGL}_2(7)$ and $L_2(8)$
have four relators on two generators.
[ATLAS presentations for $L_2(7)$ and $\operatorname{PGL}_2(7)$](https://brauer.maths.qmul.ac.uk/Atlas/lin/L27/L27.html#pres) ·
[ATLAS presentations for $L_2(8)$](https://brauer.maths.qmul.ac.uk/Atlas/lin/L28/L28.html#pres)

For each possible radical order, the computation multiplies its
[previous group-count bound](screen_1048576.py) by the relevant
extension factor. It then sums over the possible quotients,
including the three index-two extensions of $A_6$.
