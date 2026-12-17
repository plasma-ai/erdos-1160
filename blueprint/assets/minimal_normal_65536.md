# Bounds from elementary abelian normal subgroups

Write $g_s(n)$ and $g_a(n)$ for the counts of solvable and nonsolvable
groups of order $n$. The [integer computation](minimal_normal_65536.py)
gives $g_s(n)+g_a(n)<2^{191}$ for the sixteen incomplete orders between
32,769 and 50,000 whose odd part is divisible by 81 or 125. It also
bounds solvable counts beyond the available table.
[Horn's count table](https://groups.quendi.de/gap/grps.json)

## Bounding elementary abelian extensions

Every nontrivial finite solvable group has an elementary abelian minimal
normal subgroup. For a possible kernel $N=\mathbb F_p^w$, fix an abstract
quotient $Q$ of order $m=n/p^w$. Put $L=\mathrm{GL}(w,p)$ and let $s_q$
be the order of a Sylow $q$-subgroup of $L$. For every prime power
$q^b\Vert m$ choose at most $b$ generators of a Sylow $q$-subgroup of
$Q$. These tuples together generate $Q$, since the subgroup they
generate has order divisible by every Sylow order.

For each action $Q\to L$, the $q$-tuple lies in one Sylow $q$-subgroup of
$L$. Thus this tuple has one possible image if $s_q=1$, and otherwise at
most $(|L|/s_q)s_q^b$ possible images. One chosen tuple may be conjugated
into a fixed Sylow subgroup, reducing its factor by $|L|/s_q$. The
conjugation is a change of basis of $N$, so the adjusted product bounds
the number of actions up to conjugacy. Choose the largest such gain.

For a fixed action the extensions are counted by $H^2(Q,N)$. Its
restriction to a Sylow $p$-subgroup of order $p^j$ is injective, because
corestriction after restriction is multiplication by the index and the
cohomology has exponent $p$. Take a polycyclic presentation of this
subgroup with $j$ generators, $j$ power relations and $\binom j2$
conjugation relations. Lift the generators and record every relator value
in $N$. These records and the fixed action prescribe a presentation of
the extension. The prescribed group maps onto the extension and has
order at most $|N|p^j$, by quotienting by the displayed kernel. Hence
there are at most $p^{wj(j+1)/2}$ extension classes for each action.
[Brown, Lectures on the Cohomology of Groups, §3](https://pi.math.cornell.edu/~kbrown/papers/cohomology_hangzhou.pdf)

Multiplying these bounds and $g_s(m)$ gives an upper bound for each
choice of $p,w$. Sum over choices and recur on $m$, using exact solvable
counts when available. For prime-power orders it suffices to choose a
central kernel of order $p$. At $3^{10}$ this gives the bound
$3^{45}g(3^9)$, using Burrell's exact count $g(3^9)=5{,}937{,}876{,}645$.
[Burrell](https://www.tandfonline.com/doi/abs/10.1080/00927872.2023.2169706)

## The nonsolvable count at order 38,880

Every nonabelian simple composition factor at order dividing
$38{,}880=2^5\cdot3^5\cdot5$ has all three primes by Burnside's theorem.
Its Sylow 5-subgroup has order five. Leon's theorem leaves $A_5$, $A_6$
and $\mathrm O_5(3)$, and the last has 2-part $2^6$. There can be only
one nonsolvable composition factor, since it uses the single factor of
five. [Leon, Theorem 1](https://www.sciencedirect.com/science/article/pii/0021869372900087/pdf)

In a radical-free group at such an order, each minimal normal subgroup
is a product of copies of a nonabelian simple group. The composition
factor count forces a single minimal normal subgroup $S$, isomorphic to
$A_5$ or $A_6$. Its centralizer is normal and intersects it trivially.
That centralizer has order divisible only by two and three, so it is
solvable and is trivial. Hence the full group lies between $S$ and
$\operatorname{Aut}(S)$. The outer automorphism groups have orders two
and four. For $A_5$ this gives one possibility at each of 60 and 120.
For $A_6$ it gives at most one, three and one possibilities at 360, 720
and 1440, respectively. [Atlas of $A_5$](https://brauer.maths.qmul.ac.uk/Atlas/alt/A5/) · [Atlas of $A_6$](https://brauer.maths.qmul.ac.uk/Atlas/alt/A6/)

A nonsolvable group with nontrivial solvable radical has a minimal
normal subgroup within the radical and it is elementary abelian. Its
quotient remains nonsolvable. Reuse the extension recursion with the
nonsolvable quotient count, adding the possible radical-free groups at
each unlisted order. This gives

$$
g_a(38880)\le 425921837067033120301130282496<2^{99}.
$$

The computation adds this bound at 38,880 and uses the exact nonsolvable
counts for the other fifteen entries.
