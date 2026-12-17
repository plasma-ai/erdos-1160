# Three solvable orders with 2-part 131072

The [exact computation](solvable_odd_heavy_fitting.py) bounds the combined
solvable counts at these three orders by $2^{820}$.

Let $G$ be solvable of order $2^{17}h$, where $h\in\{135,189,225\}$.
Let $P=O_2(G)$ and $Q=G/P$, so $O_2(Q)=1$ and $|Q|=2^jh$ for
some $j$. The Fitting subgroup $F=F(Q)$ has odd order and is
self-centralizing, so $Q/F$ embeds in $\operatorname{Out}(F)$.
Write $F=F_3\times F_q$ with $q=5$ or $7$.

For $h=135$ or $189$, the group $\operatorname{Aut}(F_3)$ maps into
$\operatorname{GL}(d,3)$ with a 3-group kernel, where $d\le3$ is the
Frattini rank. Since neither 5 nor 7 divides $|\operatorname{GL}(3,3)|$,
we must have $F_q=C_q$. If $|F_3|\le3$, then the 3-part of
$|\operatorname{Aut}(F)|$ is at most 3, while the 3-part of $|Q/F|$
is at least 9. Thus $|F|$ is $h$ or $h/3$.

For $h=225$, the order of $\operatorname{Aut}(F_3)$ is prime to 5.
If $|F_5|\le5$, the order of $\operatorname{Aut}(F_5)$ is also prime
to 5, contradicting that $5\mid|Q/F|$. Thus $|F_5|=25$. The
3-part of $|\operatorname{Aut}(F_5)|$ is at most 3, since the two
possibilities for $F_5$ are $C_{25}$ and $C_5^2$, with automorphism
orders 20 and 480. Therefore $F_3$ is nontrivial and $|F|$ is $h$
or $h/3$ again.

When $|F|=h$, a Sylow 2-subgroup $T$ of $Q$ complements $F$ and
acts faithfully since $C_Q(F)\subseteq F$. Each image is conjugate
into a fixed Sylow 2-subgroup of $\operatorname{Aut}(F)$. A subgroup
of order $2^j$ can be specified by a tuple of $j$ generators, padding
with identities. For $f$ types of $F$ and $2^b$ an upper bound on
the 2-part of $|\operatorname{Aut}(F)|$, this gives at most
$f2^{bj}$ types of $Q$ for $j\le b$.

When $|F|=h/3$, there are two abelian types of $F$. The group
$E=Q/F$ is isomorphic to a subgroup of $\operatorname{Aut}(F)$ of
order $2^j\cdot3$. The Sylow 2-subgroup and a Sylow 3-generator
generate it, so there are at most $M^{j+1}$ images if
$|\operatorname{Aut}(F)|\le M$. The index of each Sylow subgroup
is coprime to its corresponding primary part of $F$. Restriction
in cohomology is injective on that primary part by corestriction.
The $F_q$ term in $H^2(E,F)$ vanishes because $q\nmid|E|$.
The cyclic cohomology formula gives $|H^2(C_3,F_3)|\le |F_3|$.
Thus this case contributes at most $2|F_3|M^{j+1}$ possible types
of $Q$ for $j\le c$, where $2^c$ bounds the 2-part of
$|\operatorname{Aut}(F)|$ in this case.

| $h$ | $f$ | $b$ | $M$ | $c$ | $\lvert F_3\rvert$ when $\lvert F\rvert=h/3$ |
|---:|---:|---:|---:|---:|---:|
| 135 | 5 | 7 | 192 | 6 | 9 |
| 189 | 5 | 6 | 288 | 5 | 9 |
| 225 | 4 | 9 | 960 | 6 | 3 |

The values follow from the five groups of order 27 and the two
groups at each prime-square order. For the full Fitting case,
$|\operatorname{GL}(3,3)|_2=32$, $|\operatorname{GL}(2,3)|_2=16$,
and $|\operatorname{GL}(2,5)|_2=32$ bound the applicable 2-parts
for prime-power Sylow groups via their Frattini quotients. In the
proper Fitting case, the groups of order $9$ have automorphism
orders 6 and 48, while the cyclic groups of orders 3, 5 and 7
have automorphism orders 2, 4 and 6.

Fix a Sylow 2-subgroup $S$ of $G$, with Frattini rank $d$. The
[fixed-Sylow encoding](all_group_moderate_odd_part.md#a-fixed-sylow-encoding)
gives at most
$$
2^{jd+(17-j)d_0}(hd_0+1)^{d_0}
$$
extensions for each fixed $S,Q$. The rank $d_0$ of $P$ is at most
$\min(17-j,1+2^j(d-1))$ by its order and Schreier's subgroup
generator bound. Summing over $j$ and over the ranks of $S$ with
the established order-$2^{17}$ rank bounds gives the integer counts
in [the computation](solvable_odd_heavy_fitting.py).
