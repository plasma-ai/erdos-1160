# Finite cases in Lean

These arguments support the [Lean proof outline](proof.md#lean-proof-outline). Write $g(n)$ for the number of isomorphism classes of groups of order $n$, $h(n)$ for the odd part of $n$ and $\Omega(n)$ for the number of prime factors counted with multiplicity. The comparison at exponent $m$ is with $g(2^m)$.

## Exponent fifteen

`erdos_1160_fifteen_strict` proves $g(n)<g(2^{15})$ for every $1\le n<2^{15}$. The corresponding bound for nonsimple classes is `erdos_1160_nonsimple_fifteen`. The [simple group census](../Erdos1160/FifteenSimpleCensus.lean) and [exceptional orders](../Erdos1160/PointwiseFifteenExceptions.lean) reduce the pointwise and cumulative comparisons to a bound of $2^{152}$ on the number of simple classes of order $20160$.

For $D=\binom{d+1}{2}$ write $H(d,w)=\prod_{i=0}^{w-1}(2^D-2^i)/(|\mathrm{GL}(d,2)|\,|\mathrm{GL}(w,2)|)$.

### Simple groups of order 20160

The lower bound at this exponent uses two ranks in the paper’s lower bound for class-two groups. The Frattini quotient has different dimensions in the two families, so their contributions add.

$$
 g(2^{15})\ge H(9,6)+H(10,5)\ge 2^{6269/40}>2^{152}.
$$

For the numerical inequality, replace each numerator in $H(d,w)$ by the lower bound $2^{wD}-2^w 2^{(w-1)D}$, round each quotient down and raise the sum to the fortieth power. The integer comparison with $2^{6269}$ is in [`OddFifteenPointwise.lean`](../Erdos1160/OddFifteenPointwise.lean).

First suppose a simple group $G$ of order $20160$ has a proper subgroup of order greater than $360$. Its index is at most $45$ or its order is $420$. In the latter case it has a normal subgroup of order seven by [`OrderFourHundredTwenty.lean`](../Erdos1160/OrderFourHundredTwenty.lean). This is a Sylow subgroup of $G$, and its normalizer contains the subgroup of order $420$. The number of conjugates is at most $20160/420=48$ and is one modulo seven, hence at most $43$. The action on the conjugates is faithful by simplicity.

Choose noncommuting elements of orders five and seven. They generate a subgroup of order at least $1120$, since at every smaller divisor of $20160$ divisible by $35$ such elements commute. If they generate the group, the element of order seven has just six possible cycle types on $45$ points. Otherwise the coset action has degree at most $18$. Adjoining an element of order seven outside the subgroup increases its size by a factor of at least seven. The resulting subgroup has index at most two since $20160/(7\cdot1120)<3$. An index-two subgroup would be normal, so simplicity forces the subgroup to be $G$. Write $P(d,p)$ for the number of permutations of order $p$ on $d$ points. The two cases together give at most

$$
  6P(45,5)+P(18,5)P(18,7)^2\le 2^{150}
$$

simple classes with such a proper subgroup. See [`Order20160Reduction.lean`](../Erdos1160/Order20160Reduction.lean).

Now suppose every proper subgroup has order at most $360$. Every element of order five generates $G$ with every element of order seven. Writing $n_p$ for the number of Sylow $p$-subgroups, the normalizer, character and incidence tests in [`Order20160Inventory.lean`](../Erdos1160/Order20160Inventory.lean) and its imports give

$$
  n_2\in\{105,315\},\qquad n_3=280,\qquad n_5\in\{336,2016\},\qquad n_7=960.
$$

For instance, the alternative $n_3=1120$ forces $n_5=2016$ and at least $8960$ elements of order divisible by three. The elements of orders five and seven contribute a further $8064+5760$, more than the group can accommodate.

If $n_5=336$, a Sylow five-normalizer normalizes a subgroup $L$ of order three. Its normalizer $N_G(L)$ has order $180$ or $360$. In the first case $N_G(L)$ centralizes $L$, and every nonidentity element of a Sylow three-subgroup lies in a conjugate of $L$. This contradicts the existence of a nonidentity element inverted by the Sylow normalizer. In the second case the coset action has degree $56$ and there are at least two conjugacy classes of subgroups of order three. Fix a Sylow seven-subgroup. Each proper overgroup of order divisible by three has order $21$ or $168$ and contains the full seven-normalizer. All subgroups of order three in these overgroups are consequently conjugate in $G$. Choosing a subgroup from a different class gives a generating pair of orders three and seven. Mark one point in the coset action. A permutation commuting with both generators and fixing the mark fixes every point by transitivity. Thus simultaneous relabelling has orbits of length $56!$ on the marked pairs. The number of classes is at most

$$
 \frac{56 P(56,3)P(56,7)}{56!}\le 2^{136}.
$$


If $n_5=2016$, a Sylow five-normalizer has order ten. The class product calculation in [`PairedInvolutionCentralizers.lean`](../Erdos1160/PairedInvolutionCentralizers.lean) puts an inverter of a fixed element of order five in every involution class. All these inverters are conjugate. The centralizer order $c$ of a central involution in a Sylow two-subgroup satisfies $64\mid c$, $c\mid 20160$ and $c^2\le20160$, so $c=64$. Thus every involution centralizer is a Sylow two-subgroup.

Let $D=P\cap Q$ be a largest intersection of distinct Sylow two-subgroups. Suppose $|D|>4$ and set $N=N_G(D)$. Both $N_P(D)$ and $N_Q(D)$ properly contain $D$. If $N$ were a two-group, a Sylow subgroup containing it would coincide with both $P$ and $Q$ by maximality. An element of odd prime order $p$ in $N$ acts freely on $D\setminus\{1\}$, since a nontrivial fixed point would give a fixed involution. Hence $p\mid |D|-1$. Together with $2\lvert D\rvert\mid |N|$ and $|N|\le360$, the local normalizer tests force $D$ to be abelian of order $16$ ([`Order20160BinaryMaximal.lean`](../Erdos1160/Order20160BinaryMaximal.lean)).

Suppose $A=N_P(D)$ has order $32$. It is normal in $P$ and contains a distinct $P$-conjugate of $D$. These two abelian subgroups generate $A$ and intersect in a central subgroup $E$ of order eight. For every $x\in N$, the subgroups $E$ and $xEx^{-1}$ of $D$ share an involution. Its centralizer contains $A$ and $xAx^{-1}$. Maximality forces that Sylow subgroup to equal both $P$ and $xPx^{-1}$. Hence $N$ normalizes $P$, which would give $N_Q(D)\le P\cap Q=D$. It follows by symmetry that both $P$ and $Q$ normalize $D$. Now $|N|\ge |PQ|=256$ and $64\mid |N|$, leaving only $320$ among the divisors of $20160$ at most $360$. This is impossible since a Sylow five-normalizer in $N$ would have order five or ten, giving $64$ or $32$ Sylow five-subgroups.

Thus distinct Sylow two-subgroups intersect in at most four elements. In the conjugation action of $P$ on the Sylow two-subgroups, the stabilizer of $Q$ is $P\cap Q$. Only $P$ is fixed and every other orbit has size divisible by $16$. Neither $105$ nor $315$ is one modulo $16$, a contradiction. The total bound is therefore $2^{150}+2^{136}<2^{152}$, as required. See [`Order20160Conclusion.lean`](../Erdos1160/Order20160Conclusion.lean).

### Character equations and Sylow intersections

The character argument in [`FifteenCharacterExclusions.lean`](../Erdos1160/FifteenCharacterExclusions.lean) rules out simple groups at 72 other orders. For an odd prime $p$ dividing the order exactly once, write the centralizer of a Sylow subgroup $P$ as $C=P\times K$ and set $t=[N_G(P):C]$. For each irreducible representation, take the multiplicities $m_i$ of the linear characters of $P$ on the $K$-fixed space, with $i=0$ denoting the trivial character. The rows $(m_0-m_i)$, indexed by representatives of the normalizer orbits on nontrivial characters, have squared norm $t+1$ and pairwise inner product $t$ by column orthogonality. Each row is orthogonal to the degree vector. The resulting integer equations restrict the degrees to a finite search.
For a further constraint, let $y$ be an involution, $c=|C_G(y)|$ and $w$ the number of conjugates of $y$ that invert $P$. For a row $b_\chi=m_0-m_i$, the class multiplication formula gives

$$
 p|K|\sum_\chi b_\chi\frac{|G|}{\chi(1)}\chi(y)^2=(wc)^2.
$$

Indeed the $w^2$ ordered pairs of such conjugates have products distributed equally over the $p$ cosets of $K$ in $C$, by translation of the first factor by $P$. Conversely, a product of two conjugates of $y$ in a nonidentity coset generates a subgroup containing $P$, and each factor inverts the product. Averaging the class multiplication formula over each nonidentity coset and taking the difference of multiplicities gives the identity.

Furthermore $wc$ is divisible by $|N_G(P)|$. Indeed the pairs of a conjugate of $y$ and a Sylow subgroup it inverts number both $w[G:N_G(P)]$ and $[G:C_G(y)]$ times the number of Sylow subgroups inverted by $y$. This is [`ReversingIncidence.lean`](../Erdos1160/ReversingIncidence.lean).

At order $29400$, these constraints leave centralizer orders $21$ and $84$ for a Sylow three-subgroup. In either case the normalizer of that subgroup preserves a Sylow seven-subgroup $S$ of order $49$, by [`Order29400Seven.lean`](../Erdos1160/Order29400Seven.lean). A generator of the three-subgroup acts on $S$ by an automorphism $a$ with seven fixed points and is conjugate to its inverse in the normalizer. The image of $x\mapsto a(x)x^{-1}$ has order seven and is preserved by the inverter. On this cyclic image the two automorphisms commute, so $a$ acts trivially there. Thus $a^3(x)=x$ implies $(a(x)x^{-1})^3=1$ for every $x\in S$, a contradiction.

At order $21600$, incidence counting gives $216$ Sylow five-subgroups. Fix one such subgroup $P$ of order $25$. Each nonidentity element of $P$ belongs to either one or six Sylow five-subgroups. If $a$ elements belong to six, counting orbits of $P$ on its conjugates gives $25\mid 216+24+5a$. The shared elements come in blocks of four, so $a=12$.

Each shared element $x$ has centralizer of order $300$. It contains distinct Sylow five-subgroups and therefore has a simple quotient of order $60$. A normal five-complement of order $12$ could neither map onto this quotient nor lie in its kernel. Hence some nonidentity automorphism of $P$ induced by $N_G(P)$ fixes $x$. These automorphisms commute since $|N_G(P)/P|=4$. Fix one such automorphism $u$ and put $f(y)=u(y)y^{-1}$. Its kernel and image both have order five. If a shared element $y$ is moved by $u$, an automorphism fixing $y$ also fixes $f(y)\ne1$, so its fixed subgroup is the image of $f$. The two subgroups cannot contain the twelve shared elements. See [`Order21600Simple.lean`](../Erdos1160/Order21600Simple.lean).

At order $28224$, incidence counting forces $288$ Sylow seven-subgroups. Two of them share a subgroup $R$ of order seven. For one such Sylow subgroup $P$, the normalizer $N_G(P)$ has order $98$ and acts on $P$ by the identity and inversion. It therefore normalizes $R$. The number of Sylow seven-subgroups in $H=N_G(R)$ is $|H|/98>1$ and is congruent to one modulo seven. Since $[G:H]\ge14$ by the coset action, this forces $|H|=784$. The quotient $H/R$ has order $112$ and eight Sylow seven-subgroups. Each has a normalizer of order $14$ acting by inversion, so is self-centralizing. This contradicts the order $112$ calculation in [`Order4032SevenNormalizerMaximal.lean`](../Erdos1160/Order4032SevenNormalizerMaximal.lean). See [`Order28224Quotient.lean`](../Erdos1160/Order28224Quotient.lean).

### Generation and involutions

At orders $28800$ and $32400$, two noncommuting elements $x,z$ of order five have at most one subgroup of order five centralizing both. Otherwise put $H=C_G(\{x,z\})$ and $N=N_G(H)$. Both $H$ and $N/H$ contain two distinct subgroups of order five. Indeed $x,z$ centralize $H$, and if their images generated the same cyclic subgroup, they would commute. Each of the two orders is divisible by five only once, so the Sylow congruences and the normal subgroup of order five at order $30$ force both orders to be at least $60$ (eleven does not divide $|G|$). But $N$ is proper with index at least ten, since $25\nmid 9!$.

Join conjugates of a shared subgroup of order five when they lie in a common Sylow five-subgroup. Let $d$ count the conjugates, $b$ the Sylow subgroups through one conjugate and $k$ the conjugates in one Sylow subgroup. There are $b(k-1)$ neighbors. Each leads to at least $b(k-1)+1-k$ vertices at distance two, disjoint for distinct neighbors by the common centralizer bound. Thus

$$
  d\ge 1+b(k-1)+b(k-1)(b(k-1)+1-k).
$$

At order $32400$ the Sylow and incidence tests leave $(d,b,k)=(36,6,1)$. The line normalizer has order $900$ and contains the full Sylow normalizer. Transfer forces nontrivial action on the line, so its centralizer has order $225$ or $450$. Neither contains two distinct Sylow five-subgroups. See [`Order32400Simple.lean`](../Erdos1160/Order32400Simple.lean).

At order $28800$, let $P$ be a Sylow five-subgroup and put $r=[G:N_G(P)]$. Suppose $P$ shares a line $X$ with another Sylow subgroup. Write $d_X,b_X$ for the corresponding counts. The same tests, excluding a line normalizer of order $300$ when $|N_G(P)|=50$, give

$$
  d_X<5b_X,\qquad b_X\ge 6,\qquad r\not\equiv b_X\pmod{25}.
$$

If $X$ were the only shared line in $P$, then $P$ would act freely on the Sylow subgroups not containing $X$, contrary to the congruence. Let $Y$ be a second shared line in $P$. For each Sylow subgroup through $X$ choose a conjugate of $Y$ distinct from $X$ inside it. For each of the $b_Y-1$ other Sylow subgroups through that conjugate choose a conjugate $Z$ of $X$ there distinct from the chosen line. Such choices exist by conjugacy, even if the two line orbits coincide. The lines $X,Z$ cannot commute, since otherwise they and the middle line would generate an abelian five-subgroup larger than $P$. Thus the common centralizer bound recovers the middle line from $Z$, and consecutive lines determine their Sylow subgroup. It follows that $d_X\ge b_X(b_Y-1)\ge 5b_X$, a contradiction.

If the Sylow five-subgroups intersect trivially, then $r\equiv 1\pmod{25}$ forces $r=576$. The normalizer of order $50$ acts on $P$ by the identity and inversion. The $24$ nonprincipal characters of $P$ give twelve pairs of identical multiplicity difference rows, each of squared norm three, with inner product two between distinct rows. Write these rows as $v+s e_i$ for twelve distinct coordinates $i$ and a common sign $s$. Summing the multiplicities on restriction to $P$ gives $\chi(1)\equiv v_\chi-2s\pmod{25}$ at those coordinates and $\chi(1)\equiv v_\chi\pmod{25}$ elsewhere. These congruences and the degree equations have no solution. See [`OddPlaneObstruction.lean`](../Erdos1160/OddPlaneObstruction.lean) and [`Order28800Simple.lean`](../Erdos1160/Order28800Simple.lean).

For a Sylow two-subgroup of order four, the involutions form one class. Transfer in the centralizer of an involution $y$ gives a normal odd complement $K$. The column of character averages over $yK$ has integer entries and squared norm four. Besides the principal character there are just three nonzero entries, each $\pm1$. Counting products of involutions in $yK$ inside the centralizer gives a second equation for these three characters, formalized in [`KleinMoments.lean`](../Erdos1160/KleinMoments.lean).

At order $16800$, the equations for two involution classes must hold for the same character degrees. The joint search in [`JointMoments.lean`](../Erdos1160/JointMoments.lean) rules out all possibilities. At order $27216$, the Sylow three-subgroup has order $243$ and index $112$. The argument in [`DegreeThreeAction.lean`](../Erdos1160/DegreeThreeAction.lean) rules out degree three. On a subgroup of order nine and exponent three, a character of degree three would vanish away from the identity, so the dimension of its fixed space would be $1/3$. The remaining degrees fail the involution equations.

### Order 29120

At order $29120=64\cdot5\cdot7\cdot13$, [`Order29120SimpleCount.lean`](../Erdos1160/Order29120SimpleCount.lean) gives a bound without identifying the simple groups. The Sylow subgroups at $5,7,13$ are self-centralizing, with normalizers of orders $20,14,52$. The involutions form one class of size $455$, each with centralizer of order $64$. The odd primes account for $5824,12480,6720$ elements, respectively. Each element of order $p$ has precisely $p$ factorizations into two involutions. Thus

$$
 455^2-5\cdot5824-7\cdot12480-13\cdot6720=7\cdot455
$$

pairs of involutions have product of two-power order, including the identity. For each involution $z$, exactly seven involutions $y$ give such a product $zy$.

There are $4095$ nonidentity elements of two-power order. Each commutes with at most seven involutions, since its centralizer is a two-group. Each involution commutes with $63$ such elements, so $4095\cdot7=455\cdot63$ gives equality throughout. Hence every nonidentity element of $C_G(z)$ commutes with the same seven involutions. They are all central in $C_G(z)$. Each Sylow two-subgroup is the centralizer of a central involution, so distinct ones intersect trivially and there are $455/7=65$ of them.

In the faithful action on these $65$ points, a Sylow two-subgroup acts regularly on the other $64$ points. A generator of the two-point stabilizer acts on this regular orbit by an automorphism of order seven. An involution inverting the generator exchanges the two fixed points, and together with the point stabilizer generates the group. For each of at most $267$ groups of order $64$ the automorphism has at most $64^6$ choices. Its inverters form a coset of its permutation centralizer. Two fixed points and nine cycles of length seven give a total bound of

$$
 267\cdot64^6\cdot2\cdot7^9\cdot9!<2^{89}.
$$

## The interval tests

For $16\le m\le330$, [`IntervalOrder`](../Erdos1160/WrittenProofInputs.lean) keeps orders $2^{m-1}<n<2^m$ with $\Omega(n)\ge6$ divisible by at least one of $12,32,56,80$. The following arguments explain the further exclusions. Write $R(d)$ for the count of groups of order $d$ with trivial solvable radical.

### Transfer at a small cofactor

We also exclude orders satisfying `SmallCofactorTransfer`. Write $n=pq$ with $p$ an odd prime, $p\nmid q$ and $q<8192$. Suppose every divisor $d>1$ of $q$ congruent to one modulo $p$ satisfies $\gcd(pq/d,p-1)=1$. Then a Sylow $p$-subgroup is normal or its normalizer centralizes it. In the latter case transfer gives a normal complement.

For a group $K$ of order $q$ we bound the order of a Sylow $p$-subgroup of $\operatorname{Aut}(K)$ by $q^8$. Indeed, it stabilizes a Sylow subgroup of $K$ at each prime, and the restrictions determine the automorphism. The odd Sylow subgroups have rank at most eight since $3^9>8192$. For a Sylow two-subgroup of order $2^a$, the bound on the $p$-part of its automorphism group is $4^a$. Counting the two types of split extensions gives

$$
 g(pq)\le(q+q^8)g(q).
$$

For $q\ne4096$ the earlier counts give $g(q)\le 9626303488618167820631083502$. At $q=4096$ use $4^{12}$ in place of $q^8$ and $2g(4096)\le g(12288)$ with the order-$12288$ bound. Both estimates are strictly below the Higman lower bound at exponent sixteen. See [`SmallCofactorTransfer.lean`](../Erdos1160/SmallCofactorTransfer.lean).

### One odd prime factor

For every odd prime $p$ we also have

$$
  g(2^a p)<g(2^{16})\quad(a\le13),\qquad
  g(2^a p)<g(2^{17})\quad(a\le14),\qquad
  g(2^a p)<g(2^{18})\quad(a\le15).
$$

The action on the cosets of a Sylow two-subgroup has image of order $2^b p$, where $b\le a$ and $2^b\mid p-1$. At $b=0$ we count actions on the normal Sylow two-subgroup. At $b=1$ the quotient is dihedral. For $b\ge2$ it is the semidirect product of $C_p$ by a cyclic group of order $2^b$ acting faithfully.

For $13\le a\le15$ we group the kernels of order $2^r$, $r=a-b$, by their generator rank $d$. The Sylow $p$-subgroup of the automorphism group embeds in $\mathrm{GL}_d(2)$. For $d\le15$ its order is at most $2^{d+1}$, and at most $2^d$ for $p\ge5$ and $d\le14$. If $I_d$ counts matrices in $\mathrm{GL}_d(2)$ whose square is the identity, the dihedral quotient contributes at most $2^{d+1} I_d 2^{d(r-d)} 2^r$ extensions per kernel. For $b=2$ we use $2^d 2^{rd} 2^r$. At $b\ge3$ we may replace $d$ by $r$ in this last estimate. Counting index-two extensions of groups of order $2^{13}$ by rank also gives $g(2^{14})\le2^{222}$. The resulting bounds for each $b$ are $2^{191}$ at $a=13$, $2^{237}$ at $a=14$ and $2^{290}$ at $a=15$. For $a\le12$ the uniform bound per $b$ is $2^{190}$.

There are at most $a+1$ choices of $b$. The [finite Higman bound](../Erdos1160/HigmanClassTwoEffective.lean) maximizes over the generator rank $d$. Taking $d=10,11,11$ at exponents $16,17,18$, respectively, gives

$$
\begin{aligned}
14\cdot2^{191}&<2^{197}<g(2^{16}),\\
15\cdot2^{237}&<2^{242}<g(2^{17}),\\
16\cdot2^{290}&<2^{295}<g(2^{18}).
\end{aligned}
$$

These bounds cover the sum over $b$ in each case. See [`PrimeBinaryCover.lean`](../Erdos1160/PrimeBinaryCover.lean) and [`PrimeBinaryRanks.lean`](../Erdos1160/PrimeBinaryRanks.lean).

We can state the comparison more simply when $2^a p\le2^m$. For $m\ge16$ and $a\le15$ we have $g(2^a p)<g(2^m)$. Indeed $a+2\le m$, with equality only for $p=3$. The two additional comparisons are therefore at $49152$ and $98304$. See [`PrimeBinaryInterval.lean`](../Erdos1160/PrimeBinaryInterval.lean).

To count the possible binary kernels, the recurrence in [`BinaryRankStep.lean`](../Erdos1160/BinaryRankStep.lean) passes from bounds at order $2^{a-1}$ to bounds at $2^a$ for each generator rank. At ranks below four we pass to a quotient of order $2^{a-1}$, and at rank four we use the distribution of dimensions of the possible extensions. At higher ranks we separate groups with central Frattini subgroup. Where an index-two subgroup has the same Frattini subgroup, its generator rank is one less. The remaining groups have a small third layer, counted separately in [`BinaryIndexTwoParents.lean`](../Erdos1160/BinaryIndexTwoParents.lean). In particular $g(2^{15})\le2^{274}$.

For $3\cdot2^a$ we first count groups with a normal Sylow subgroup by rank. In the remaining cases we count extensions with quotient $S_4$ or a dihedral group of order six. For the dihedral quotient consider the square of a lift of the reflection chosen to invert a rotation of order three. Both the rotation and the reflection fix this square. On the $d$-dimensional fixed subspace of the rotation in the Frattini quotient of the kernel, a reflection matrix $B$ with $\operatorname{rank}(B-I)=r$ permits only $2^{d-r}$ choices for the image of the square. Weighting each such matrix by this number before summing gives

$$
  g(49152)\le 2^{197},\qquad g(98304)\le 2^{241}+2^{230}+3\cdot 2^{240}.
$$

See [`FixedInvolutions.lean`](../Erdos1160/FixedInvolutions.lean) and [`OddThreeRankCount.lean`](../Erdos1160/OddThreeRankCount.lean).

### Odd parts 9 and 15

For $q\in\{9,15\}$ we have $g(2^a q)<g(2^m)$ whenever $a\le14$ and $2^a q\le2^m$. This covers both odd parts through $m=18$. For $12\le a\le14$ it suffices to take $m=a+4$. A normal Sylow two-subgroup gives a coprime action on a group of order $2^a$. A normal subgroup of order three, or of order five when $q=15$, reduces the count to extensions of groups with prime odd part. At $q=9$ we also count groups with a normal subgroup of order nine.

In the remaining solvable cases write $N=O_2(G)$, $|N|=2^k$, $b=a-k$ and $r$ for the generator rank of $N$. For $q=9$ the quotient $G/N$ has at most $5,5,291,3112$ types for $b=1,2,3,4$ respectively. For $q=15$ the bounds are $3,3,1$ for $b=1,2,3$. For each pair of kernel and quotient types the extension count is at most

$$
  A_q\,D^{\min(b,2)} C^{\binom{b+1}{2}},\qquad
  D=2^{\binom r2+r(k-r)},\quad C=2^{k-4}.
$$

Here $A_q$ bounds the choices of the odd action up to conjugation, $D$ bounds the choices for each binary generator action and the relators lie in a fixed subgroup of order at most $C$. At $q=9$ the two odd generators can be conjugated together into a Sylow three-subgroup of $\operatorname{Aut}(N)$. Thus $A_9=3^{2(t+v_3(t!))}$ suffices, where $t=\lfloor r/2\rfloor$. At $q=15$ first conjugate the generator of order three, then conjugate the generator of order five inside its centralizer. We can take $A_{15}=6075$ for $k\le9$, $18225$ for $k=10$ and $3^9 5^3$ for $11\le k\le14$. An automorphism of order five fixes a subgroup of index at least sixteen, since the index is a power of two greater than one and congruent to one modulo five.

Only $q=15$ permits a nonsolvable group. The quotient is then $A_5$ or $S_5$, with $b=2$ or $3$. Generators satisfying $x^2=y^5=1$ give the bound

$$
 I_r\,2^{r(k-r)}5^{\lfloor r/4\rfloor}2^{k\binom{b+1}{2}}
$$

per kernel and quotient type. Multiplying each bound by the number of kernel types of rank $r$ and summing gives the six comparisons with Higman's lower bound. See [`OddNineRanks.lean`](../Erdos1160/OddNineRanks.lean), [`OddFifteenRanks.lean`](../Erdos1160/OddFifteenRanks.lean) and [`NineFifteen.lean`](../Erdos1160/NineFifteen.lean).

### Prime squares

We can cover all odd parts $p^2$ with $p$ prime for $16\le m\le18$. The case $p=3$ is above. For $p\ge5$, Burnside's theorem gives solvability. Put $|O_2(G)|=2^r$ and $u=a-r$. The quotient has a normal self-centralizing Sylow $p$-subgroup of order $p^2$. Its binary complement acts faithfully and needs at most $\min(3,u)$ generators. There are at most $2(2p^2)^3$ quotient models, allowing both groups of order $p^2$ and placing the complement in a fixed Sylow two-subgroup of the automorphism group.

Let $L(r)$ bound the order of a Sylow $p$-subgroup of the automorphism group of a binary kernel of order $2^r$. Two odd generator actions cost at most $L(r)^2$ choices. For each generator of the complement use a Sylow two-subgroup of the normalizer of the odd action image. Accounting for the relators gives

$$
 g(2^a p^2)\le 2(2p^2)^3\sum_{u=0}^a
 g(2^{a-u})L(a-u)^2
 2^{\min(3,u)\binom{a-u}{2}+(a-u)\binom{u+1}{2}}.
$$

At five, $a\le m-5$ and $L(r)=5^{\lfloor r/4\rfloor}$ suffices since $r\le13$. At larger primes, $a\le m-6$ and $L(r)=2^r$ suffices since $r<3p$. Here we may replace the coefficient outside the sum by $2^{58}$ using $p^2\le2^{18}$. By monotonicity under doubling we need check only $a=m-5$ or $a=m-6$ respectively. See [`PrimeSquareBinaryInterval.lean`](../Erdos1160/PrimeSquareBinaryInterval.lean).

### Possible simple quotients

There is a further restriction in the ranges of the cubic bound in the paper’s section on chief factors. Among the divisors of $n$, the Sylow tests must leave a possible nonabelian simple order other than $60$. Such a group has at least five prime factors counted with multiplicity, and its order is divisible by $8$ or $12$. For primes dividing the order exactly once, the tests use a single choice of Sylow counts across all pairs of normalizers and the character equations.

For such a prime $p$ and a candidate simple order $s$, write $r$ for the Sylow count. The normalizer has order $s/r=pct$, where $pc$ is the centralizer order and $t$ divides $p-1$. The character equations must admit a row for this choice. If $c$ is even, one involution class size must allow every degree forced by the row search. If the initial row search forces $c=1$, the involution moment equations use the resulting $t$ and $(p-1)/t$ exceptional characters. See [`SimpleCharacterTest.lean`](../Erdos1160/SimpleCharacterTest.lean) and [`IntervalCharacterMoments.lean`](../Erdos1160/IntervalCharacterMoments.lean).

If no divisor passes, every nonabelian simple group of order dividing $n$ is isomorphic to $A_5$. This gives both the two-generator bound and the bound on the number of simple classes required in the cubic estimate. See [`IntervalSimpleDivisors.lean`](../Erdos1160/IntervalSimpleDivisors.lean).

In the same ranges we can also bound $R(d)$ directly for each $d\mid n$ with $d>1024$ and at least three distinct prime factors. Let $S$ contain all possible orders of nonabelian simple groups dividing $d$, after the Sylow tests and the exclusions at exponent fifteen. If $st\nmid d$ for all $s,t\in S$, including $s=t$, each group counted by $R(d)$ has simple socle. For $s\in S$ let $B_s$ bound the number of simple types and $A_s$ the orders of their automorphism groups. The subgroup count in the paper’s section on chief factors gives

$$
 R(d)\le \sum_{s\in S} B_s\lfloor A_s/s\rfloor^{\Omega(d/s)}.
$$

Indeed, the subgroup of the outer automorphism group has order $d/s$ and needs at most $\Omega(d/s)$ generators. If at each such $d$ these bounds give a sum at most $d^2\,2^{C(d)}/4$, the cubic estimate applies. See [`IntervalSocleBound.lean`](../Erdos1160/IntervalSocleBound.lean).

For both this sum and the recurrence below, [`IntervalSimpleActions.lean`](../Erdos1160/IntervalSimpleActions.lean) tests subgroups containing a Sylow subgroup and intersections of Sylow subgroups of order $p^2$. The coset action of a simple group on a proper subgroup is faithful, so a degree bound of one excludes the order. At orders congruent to four modulo eight we also test the involution section equations. For simple factors of order $s<2^{15}$ we reuse class counts at $s$ itself. When the generators of prime order can be chosen in number at most $r$, their images give $A_s\le s^r$. See [`IntervalFactorBounds.lean`](../Erdos1160/IntervalFactorBounds.lean).

### The chief-factor recurrence

We can also use the chief-factor recurrence in that section directly, without the restriction on $v_2(n)$ in the cubic estimate. Let $S$ contain the possible nonabelian simple orders properly dividing $n$. Suppose we have bounds $B_s,A_s$ as above for $s\in S$ and no product of three orders in $S$, with repetitions allowed, divides $n$. The socle of a nontrivial group with trivial solvable radical then has at most two simple factors. For a pair of orders $a,b$ the automorphism group of the socle has order at most $2a^{\Omega(a)}b^{\Omega(b)}$, by counting generator images and allowing a swap of the factors. We may count ordered pairs and use this bound also for the outer automorphism group. See [`IntervalSoclePairs.lean`](../Erdos1160/IntervalSoclePairs.lean).

Set $T(1)=1$. For $t\mid n$ with $t>1$, write $q=t/d$ and $e=v_p(q)$ in the last sum and take

$$
\begin{aligned}
 T(t)={}&\sum_{\substack{s\in S\\s\mid t}}B_s\lfloor A_s/s\rfloor^{\Omega(t/s)}
       +\sum_{\substack{a,b\in S\\ab\mid t}}B_aB_b
          \big(2a^{\Omega(a)}b^{\Omega(b)}\big)^{\Omega(t/(ab))}\\
       &+\sum_{\substack{d=p^r\mid t\\r\ge1}}T(q)A(d,q)d^{\binom{e+1}{2}}.
\end{aligned}
$$

At a divisor $t$ with a separate bound $g(t)\le B$, we may put $T(t)=B$ instead. This applies at eleven small orders, including $8$, $16$ and $32$. Induction gives $g(t)\le T(t)$ at every proper divisor. At $t=n$ the only omitted socle has order $n$, in which case the group itself is simple. Thus $g(n)\le T(n)+b$ if $b$ bounds the number of nonabelian simple groups of order $n$. We may take $b=0$ when the tests exclude this order. The proof in [`IntervalChief.lean`](../Erdos1160/IntervalChief.lean) checks the inequality at every divisor and compares $T(n)+b$ with the Higman lower bound.

### Permutation degrees and character tests

For the odd parts $33,39,51,55,57$ we can restrict the recurrence to solvable groups whose Sylow $p$-subgroup $P$ is not normal, where $p$ is the largest prime divisor. Write $t$ for the order at a given step and $N$ for the elementary abelian chief factor of order $d$ being removed. If $PN/N$ is normal, then $PN$ is normal and the Frattini argument gives $G=N_G(P)N$. Hence $[G:N_G(P)]$ divides $d$. Unless $d$ has a divisor greater than one congruent to one modulo $p$, the image of $P$ must still be nonnormal in the quotient. The restricted count is zero when $p\nmid t$. Whenever the full quotient count is needed here, $t/d<1024$ and we use $g(t/d)\le2^{51}$.

The character test at $p$ excludes every nonabelian simple divisor order with three distinct prime factors. Burnside's theorem excludes the others. At the top order $n$, groups with $P$ normal contribute at most $(n/p)g(n/p)$. One divisor table at binary exponent twelve covers ten, eleven and twelve, giving strict comparisons for $16\le m\le18$ at fifteen orders. See [`SylowLift.lean`](../Erdos1160/SylowLift.lean) and [`SylowLiftOrders.lean`](../Erdos1160/SylowLiftOrders.lean).

The following argument supplies both bounds at 27 orders. Write $s=p^a m$ with $p$ odd and $p\nmid m$. Fix a Sylow $p$-subgroup $P$ of a nonabelian simple group of order $s$. Every proper subgroup containing $P$ has order $p^a j$ with $j\mid m$, $j<m$ and $s\mid(m/j)!$ by the coset action. Suppose each such $j$ is less than $p^2$. Then $P$ and two elements of order $p$ suffice to generate the group. Indeed, the elements of order $p$ generate by simplicity. Each time we adjoin one outside the current subgroup, the order grows by a factor of at least $p$, by counting distinct cosets.

Suppose the degree tests give a faithful action on $d$ letters and $v_p(d!)=a+k$. Conjugate $P$ into a fixed Sylow subgroup of the symmetric group. The subgroup bound for odd $p$ gives at most $2p^{ka}$ choices for its image. If $I_p(d)$ is the number of permutations of order $p$ on $d$ letters, we can take $B_s=2p^{ka} I_p(d)^2$. For the automorphisms, choose $r$ with $s\nmid\lfloor s/p^r\rfloor!$. No proper subgroup has order at least $p^r$, so $r$ elements of order $p$ suffice and $A_s=s^r$ is valid. See [`IntervalSylowMark.lean`](../Erdos1160/IntervalSylowMark.lean).

At 20 further orders $s$, the Sylow tests force $p+1$ Sylow subgroups of order $p$ for an odd prime $p$ with $s<p^2(p+1)$. The action on them is faithful and even. A Sylow subgroup $P$ acts by a $p$-cycle, so $2s/(p+1)$ divides $p(p-1)$ by the order of its normalizer in the alternating group. This excludes six orders. Every proper subgroup containing $P$ has index at least $p$ by the coset action. If it fails to normalize $P$, it has at least $p+1$ Sylow $p$-subgroups, contradicting $s<p^2(p+1)$. Since involutions generate the group, we can adjoin one outside the normalizer of $P$ to generate the group with $P$. Conjugating $P$ to a fixed subgroup leaves at most $I_2(p+1)$ choices. See [`IntervalSuccessor.lean`](../Erdos1160/IntervalSuccessor.lean).

At 16 orders we choose the primes of the generators separately. Allow $p=2$ as well. Choose $x$ of prime order $q\ne p$ outside $N_G(P)$. If $K=\langle P,x\rangle$ is proper, write $|K|=p^a j$. Then $q\mid j$, and the number of Sylow $p$-subgroups of $K$ is a divisor of $j$ greater than one and congruent to one modulo $p$. If $p$ is odd and $j\equiv2\pmod4$, all Sylow $p$-subgroups lie in the kernel of the sign of the regular action. An involution acts there by an odd number of transpositions, so this kernel has index two. The Sylow count then divides $j/2$.

Write $M(u)=2p^{a(v_p(u!)-a)}$ for odd $p$. For $p=2$ take $M(u)=\prod_{i=a+1}^{v_2(u!)}2^i$, by counting chains of subgroups of index two in a Sylow subgroup of the symmetric group. If $K=G$, the action of degree $d$ gives at most $M(d) I_q(d)$ possibilities. Otherwise choose $y$ of prime order $r$ outside $K$. If $e$ bounds $\min(d,m/j)$ for all possible $j$, the groups generated by $P,x,y$ contribute at most $M(e) I_q(e) I_r(e)$ further classes. For the 16 orders above we check $s\nmid\lfloor m/(jr)\rfloor!$ for all possible $j$, so $\langle K,y\rangle$ cannot be proper.

At seven more orders we bound the degree in stages. If $\langle K,y\rangle$ is proper, its index is at most $m/(jr)$ and its coset action is faithful. At order $35280$ the degree-$15$ stage rules out this case. At the other six orders we repeat the count at a smaller degree, choosing the generator orders afresh. At order $132300$ the successive degrees are $50,45,30,18$. See [`IntervalStagedBounds.lean`](../Erdos1160/IntervalStagedBounds.lean).

Suppose $a=2$ and let $r$ count the Sylow $p$-subgroups. If $p^2\nmid r-1$, conjugation by $P$ gives an orbit of length $p$ on the other Sylow subgroups. Thus two Sylow subgroups intersect in a subgroup $L$ of order $p$. Both normalize $L$, and their images in $N_G(L)/L$ are distinct Sylow subgroups. At $p=11$ the incidence tests at seven orders leave only the quotient orders $132,264,396,528,924$. At each of these orders the Sylow eleven-subgroup is normal, a contradiction. See [`SharedEleven.lean`](../Erdos1160/SharedEleven.lean).

Join distinct conjugates of $L$ if a Sylow $p$-subgroup contains both. Write $i$ for the number of vertices, $b$ for the number of Sylow subgroups through a vertex and $k$ for the number of vertices in each Sylow subgroup. Then $ib=rk$ and every vertex has $u=b(k-1)$ neighbors. If two vertices at distance two have two common neighbors, choose generators $x,z$ of the two vertices. They do not commute. Their common centralizer $C$ contains the two neighbors. In $N_G(C)/C$ the images of $x,z$ generate distinct subgroups of order $p$, since otherwise $x$ and $z$ would commute. As $p^3\nmid s$, the Sylow congruence gives at least $p(p+1)$ elements in each of $C$ and $N_G(C)/C$. Hence the action of $G$ on the cosets of the normalizer has degree at most $s/[p(p+1)]^2$.

Otherwise, each neighbor of a fixed vertex gives at least $u+1-k$ distinct vertices at distance two. Indeed any triangle lies in one Sylow subgroup since its three vertices commute. Thus $1+u+u(u+1-k)\le i$. At $p=7$ this test gives degrees at most $15,36,23$ at orders $35280,42336,70560$ respectively. See [`PrimeSquareDistance.lean`](../Erdos1160/PrimeSquareDistance.lean) and [`SevenLineBounds.lean`](../Erdos1160/SevenLineBounds.lean).

### Sylow counts and involutions

To restrict the Sylow counts, suppose a Sylow $p$-subgroup $P$ normalizes a Sylow $q$-subgroup $Q$ for distinct primes. Such a pair exists if $p$ does not divide the number of Sylow $q$-subgroups. The fixed subgroup of $Q$ has order congruent to $|Q|$ modulo $p$. If the only divisor in this residue class is $|Q|$, the two groups centralize each other. Let $c$ count Sylow $p$-subgroups of $N_G(Q)$ and $b$ count Sylow $q$-subgroups of $N_G(P)$. The stabilizers of $P$ and $Q$ in these respective actions both equal $N_G(P)\cap N_G(Q)$, so

$$
  |N_G(Q)|\,b=|N_G(P)|\,c.
$$

Combining this identity with the Sylow congruences and the character and intersection tests excludes five orders in [`IntervalSylowConflicts.lean`](../Erdos1160/IntervalSylowConflicts.lean). At order $97020$ it rules out $99$ Sylow seven-subgroups, leaving a permutation degree of at most $44$ by the intersection test.

Suppose a Sylow subgroup of odd prime order $p$ is self-centralizing and its normalizer has order $2p$. For an involution central in a Sylow two-subgroup, write $c$ for its centralizer order. Then $2^{v_2(s)}\mid c$ and the class square bound gives $c^2\le s$. The consecutive character degrees $d,d+1$ both divide $s$. For an integral character value $v$ with $|v|<d$, the class product formula gives

$$
 s(d-v)^2=pc^2d(d+1).
$$

In particular $s\mid pc^2d(d+1)$ and $pc^2<4s$. At orders $34560$ and $96000$ the divisibility and the bound $c^2\le s$ already exclude every possibility. See [`IntervalCentralDivisibility.lean`](../Erdos1160/IntervalCentralDivisibility.lean).

Every involution class contains an element inverting a fixed generator of the Sylow $p$-subgroup, since the class product coefficient is positive. The inverters form one orbit under conjugation by this subgroup, so all involutions are conjugate. At order $124992$, taking $p=31$ forces $c=64$. Yet an involution in the normalizer of a Sylow seven-subgroup has centralizer order divisible by six. See [`Order124992Involutions.lean`](../Erdos1160/Order124992Involutions.lean).

At order $42840$ the involution equations at $17$ have no solution. At order $63960$ the centralizer of each Sylow five-subgroup has odd order. Thus five divides every involution class size, since otherwise an involution would commute with an element of order five. With this restriction the involution equations at $41$ have no solution. See [`IntervalOddCentralizers.lean`](../Erdos1160/IntervalOddCentralizers.lean).

Let $P$ be a Sylow subgroup of odd prime order $p$. If the number of its conjugates is odd, $N_G(P)$ contains a Sylow two-subgroup of $G$. If $|C_G(P)|$ were also odd, this two-subgroup would embed in the cyclic group $\operatorname{Aut}(P)$. Transfer rules this out. Applying the parity restriction to the same normalizer and centralizer orders as the character equations excludes five orders. See [`SylowParity.lean`](../Erdos1160/SylowParity.lean).

When $4\mid s$ and $8\nmid s$, all involutions are conjugate. Thus $|C_G(P)|$ is even if and only if $p$ divides the centralizer order of a fixed involution $z$. Suppose instead that $|C_G(P)|=pc$ with $c$ an odd prime and $|N_G(P)|$ even. Write $K$ for the normal odd complement in $C_G(z)$. Every nonprincipal irreducible character of odd degree with a nonzero $K$-fixed space has degree greater than $p$. Indeed the complement of order $c$ in $C_G(P)$ is normalized by an involution. Its fixed space then has positive dimension strictly smaller than the degree. At degree at most $p$, this dimension is prime to $p$, so the fixed space bound forces a degree greater than $p$. See [`KleinPrimeCentralizer.lean`](../Erdos1160/KleinPrimeCentralizer.lean).

The involution section excludes seven further orders. The centralizer conditions alone exclude $49140$, $64260$, $69300$, $107100$ and $161700$. At $153900$ the section requires degree nine, which the character equations at $19$ exclude. At $182700$ the same conflict occurs for degree fifteen at $29$. See [`IntervalKleinOrders.lean`](../Erdos1160/IntervalKleinOrders.lean).

The table in [`IntervalChiefTable.lean`](../Erdos1160/IntervalChiefTable.lean) verifies strict comparisons at 166 distinct orders, including orders where the tests exclude all simple groups. There are 50 comparisons at exponent 16, 42 at 17 and 74 at 18.

### Products of distinct primes

The remaining product of distinct odd primes between $32$ and $64$ is $35$. All groups of order dividing $2^{12}\cdot 35$ are solvable by the simple order tests. In the solvable recurrence a binary factor of dimension $r\ge2$ has zero cost whenever the greatest common divisor of the quotient order and $|\mathrm{GL}_r(2)|$ is a power of two. Indeed the image then fixes a nonzero vector, contradicting irreducibility. In particular a factor of order four cannot occur here. With the bounds for $2^a\cdot 5$ and $2^a\cdot 7$ at $a=10,11,12$, one table for the divisors of $143360$ gives the three strict comparisons. See [`SolvableInterval.lean`](../Erdos1160/SolvableInterval.lean).

For odd part $21$, let $11\le a\le13$ and put $Q=G/O_2(G)$ for a group of order $2^a\cdot21$. The solvable quotients have order $21$, $42$ or $84$. In the nonsolvable case $|Q|=168$ or $336$. For each of these two nonsolvable quotient orders, a subgroup $H$ of order $21$ and one further element generate $Q$.

To see this at order $336$, take the sign kernel $K$ of order $168$ in the action on the eight Sylow seven-subgroups. The normalizer $H$ in $K$ of a Sylow seven-subgroup is maximal in $K$. It cannot be normal in $Q$, since then both $H$ and $Q/H$ would be solvable. The elements outside $K$ generate $Q$, so some $x$ outside $K$ fails to normalize $H$. Then $\langle H,x\rangle\cap K$ contains both $H$ and $xHx^{-1}$ and hence equals $K$. As $K$ has index two, $\langle H,x\rangle=Q$.

Write $|Q|=2^b\cdot21$ and $r=a-b$. For $b=3,4$ the respective bounds on the number of quotient classes are $c_3=240$ and $c_4=120$. The two generators of $H$ contribute at most $(4^r)^2$ choices up to conjugacy. Bounding the image of the extra generator and the defects on a Sylow two-subgroup gives at most

$$
 c_b\,g(2^r)\, 2^{4r+r^2+r\binom{b+1}{2}}
$$

classes for each $b$. Adding the three solvable bounds gives $g(2^a\cdot21)<g(2^{a+5})$ in [`OddTwentyOneInterval.lean`](../Erdos1160/OddTwentyOneInterval.lean).

### Odd part 27 and the remaining orders

For odd part $27$, write the order as $2^a\cdot27$ with $11\le a\le13$. A normal nontrivial ternary subgroup permits a chief factor of order $3$, $9$ or $27$. Otherwise pass to the quotient by the binary core. When its Sylow three-subgroup is normal, the quotient has order $2^b\cdot27$ with $0\le b\le5$. Put $r=a-b$. The action on the binary kernel has at most $(3^8)^3$ choices for the three odd generators after conjugacy. The contribution for this $b$ is bounded by

$$
 g(2^r) g(2^b\cdot27) (3^8)^3
 2^{\min(3,b)\binom{r}{2}+(r-4)\binom{b+1}{2}}.
$$

The subtraction of four uses the fixed point bound for the faithful odd action.

The other quotient orders are $216$ and $432$. At $216$ the split extension by a cyclic group of order three costs at most $729^2 g(2^a\cdot9)$. At $432$ the quotient is the affine plane group over $\mathbf F_3$. A Sylow two-subgroup maps onto a two-generator group of order $16$, so its rank is at most $a-2$. Thus marking the quotient on this Sylow subgroup costs at most $2^{4(a-2)}$ choices. The remaining extension count is at most $2^{(a-4)^2} 243^2$ for each marking. Summing these bounds gives the three strict comparisons in [`OddTwentySevenInterval.lean`](../Erdos1160/OddTwentySevenInterval.lean).

For $1\le n\le 2^m$ with $m\le18$ and odd part below $64$, these comparisons leave only seven orders to check for $g(n)\le g(2^m)$. Group the orders by the least $k$ such that $n\le2^k$. At $k=16$ and $k=17$ the remaining odd parts are $45,63$. At $k=18$ they are $3,45,63$. The proof in [`WrittenProofInputs.lean`](../Erdos1160/WrittenProofInputs.lean) checks all odd parts below $64$ and all binary exponents below $18$ in the three open intervals.

## Comparison targets

These are the names in [`comparator.json`](../comparator.json) in the namespace `Erdos1160`. The statements are in [`Challenge.lean`](../Challenge.lean). The separate theorem `erdos_1160_of_written_proof` in [`Solution.lean`](../Solution.lean) assumes the four inputs described in the [outline](proof.md#the-four-hypotheses-and-related-reductions).

### Doubling and the lower bound

- `erdos_1160_two_mul`
- `erdos_1160_two_pow_lt`
- `erdos_1160_higman`

### Pointwise comparisons through exponent fourteen

- `erdos_1160_of_le_two`
- `erdos_1160_of_le_four`
- `erdos_1160_of_le_five`
- `erdos_1160_of_le_six`
- `erdos_1160_of_le_seven`
- `erdos_1160_of_le_eight`
- `erdos_1160_of_le_nine`
- `erdos_1160_of_le_eleven`
- `erdos_1160_of_le_twelve`
- `erdos_1160_of_le_thirteen`
- `erdos_1160_of_le_fourteen`

### Order restrictions and exponent fifteen

- `erdos_1160_of_not_eight_or_twelve_dvd`
- `erdos_1160_of_primeFactorsList_length_le_five`
- `erdos_1160_two_pow_mul_prime`
- `erdos_1160_fifteen_strict`
- `erdos_1160_nonsimple_fifteen`
- `erdos_1160_of_le_fifteen`
- `erdos_1160_of_not_dvd`
- `erdos_1160_solvable`
- `erdos_1160_of_two_prime_divisors`
- `erdos_1160_of_bounded_odd_part`
- `cumulative_solvable_and_bounded_odd_part`
- `erdos_1160_of_coprime`
- `erdos_1160_odd_normal_subgroup`
- `erdos_1160_of_unique_odd_sylow`
- `erdos_1160_of_odd_prime_power`

### Comparisons assuming two simple group bounds

- `erdos_1160_of_simple_census`
- `erdos_1160_tail_of_simple_census`
- `cumulative_tail_of_simple_census`

### Strict cumulative comparisons

- `cumulative_seven`
- `cumulative_eight`
- `cumulative_nine_lt`
- `cumulative_ten_lt`
- `cumulative_eleven_lt`
- `cumulative_twelve_lt`
- `cumulative_thirteen_lt`
- `cumulative_fourteen_lt`
- `cumulative_fifteen_lt`
