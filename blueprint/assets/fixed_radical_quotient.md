# Counting groups above a fixed radical-free quotient

Fix a radical-free group $Q$. For each multiple $n$ of $|Q|$, count
the groups of order $n$ whose quotient by the solvable radical is
isomorphic to $Q$. Further classify the groups by the Frattini
rank of a Sylow subgroup at every prime dividing $n$.

At $n=|Q|$ the quotient itself is the only group. Assign an upper
bound of one to every feasible rank profile. At a prime with Sylow
exponent $a>0$, allow ranks one through $a$. At a prime with
exponent zero, allow just rank zero.

For a group $G$ of larger order, choose an elementary abelian
minimal normal subgroup $N$ inside the solvable radical. Put
$|N|=p^u$ and let $H=G/N$. The solvable radical of $H$ is the image
of the solvable radical of $G$, so its radical-free quotient is
still $Q$. The conjugation action of $H$ on $N$ is an irreducible
$\mathbb F_p[H]$-module. Every irreducible module is a quotient of
the regular module, so there are at most $|H|$ choices up to module
isomorphism. For $p=2$ and $u=1$ the sole action is trivial.

Fix the quotient $H$ and an action. Let $P$ be a Sylow $p$-subgroup
of $H$, of order $p^a$ and Frattini rank $d$. Its preimage $E$ in
$G$ is a Sylow $p$-subgroup. For rank gain $s$ from $P$ to $E$,
the intersection $L=N\cap\Phi(E)$ has dimension $u-s$, because
$\Phi(E)$ maps onto $\Phi(P)$. There are
$\genfrac{[}{]}{0pt}{}{u}{u-s}_p$ choices for this subspace.
The Sylow ranks at other primes stay the same, since the projection
maps those Sylow subgroups isomorphically onto ones in $H$.

Restriction from $H^2(H,N)$ to $H^2(P,N)$ is injective because
$|H:P|$ is coprime to $p$. A presentation of $P$ on $d$ generators
needs at most $d(2a+1-d)/2$ relators. Each relator has exponent
sums divisible by $p$, since these generators map to a basis of
the Frattini quotient. Its value on the lifts to $E$ lies in $L$.
For each fixed action and choice of $L$, the relator values determine
the restricted extension. To see this, prescribe the conjugation
actions and the relator values on lifts of the $d$ generators
alongside a presentation of the kernel. The resulting group maps
onto $E$, with order at most $|N||P|$, so it is isomorphic to $E$.
[Rank-based presentation](odd_order_comparison.md) ·
[Extension count and cohomological restriction](solvable_large_odd_part.md)

The multiplier for this transition of exponent and rank profiles is
therefore at most
$$
\genfrac{[}{]}{0pt}{}{u}{u-s}_p
p^{(u-s)d(2a+1-d)/2}
\begin{cases}
1,&(p,u)=(2,1),\\
|H|,&\text{otherwise}.
\end{cases}
$$
Sum all allowed transitions with one Sylow exponent increased from
$a$ to $a+u$ and the corresponding rank from $d$ to $d+s$. The
initial exponent profile comes from $Q$ and the final one from
$n$. Every quotient by a minimal normal subgroup decreases one
exponent without going below the corresponding exponent of $|Q|$,
so these states suffice.

## The order 29491200

The simple orders dividing $29491200$ are $60$ and $360$. Thus an
almost-simple radical-free quotient has socle $A_5$ or $A_6$.
The outer group of $A_5$ is cyclic of order two, and that of $A_6$
is elementary abelian of order four. The quotient orders are
$60,120,360,720,1440$ with multiplicities at most $1,1,1,3,1$.
The only socle with more than one factor is $A_5^2$. Automorphisms
act on its two simple factors by automorphisms of each factor and
by interchanging them. Thus its outer group is $C_2^2\rtimes C_2$,
with the last factor swapping the first two. This is the dihedral
group of order eight, with five subgroups of order two and three
of order four. The corresponding quotient orders are
$3600,7200,14400,28800$ with multiplicities at most $1,5,3,1$.
[Breuer's simple groups by order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

Sum the nine per-quotient rank recurrences with these multiplicities.
The [exact computation](fixed_radical_quotient.py) gives a bound below
$2^{725}$ for the total count.
