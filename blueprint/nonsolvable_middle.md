# Pointwise nonsolvable group counts for exponents 28 through 330

Let $g_{\rm ns}(N)$ count isomorphism classes of nonsolvable groups of order $N$. The comparison below gives $g_{\rm ns}(N)\le 2^{-19}g(2^m)$ whenever $28\le m\le330$ and $N\le 2^m$, subject to the binary group count inputs specified below. It uses no cumulative comparison at another exponent. [Integer and rational computation](nonsolvable_middle.py)

Write $N=2^ah$, where $h$ is odd, and $b=\lceil\log_2h\rceil$. A nonsolvable group has a nonabelian simple composition factor. Feit and Thompson's odd-order theorem, Burnside's two-prime theorem and the sign of the regular action give $a\ge2$ and at least two distinct odd prime divisors. In the last assertion about the even part, an involution in a group of twice odd order acts as an odd permutation. This gives an index-two normal subgroup of odd order. It suffices to use $m_0=\max(28,a+b)$. Larger target exponents follow by the injectivity of $P\mapsto P\times C_2$ on binary group types. The computation uses the integer lower exponent
$$
 L(m)=\left\lfloor (2m^3-12m^2+6m-54)/27\right\rfloor
 \le \log_2g(2^m).
$$
The lower bound holds for every $m\ge6$. [Higman’s lower bound](proof.md#reductions) · [Construction and count](assets/order_4096.md#order-4096) · [Derivation of $J(m)$](base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

## Counting above a fixed Sylow subgroup

Fix $S\in\operatorname{Syl}_2(G)$ of rank $d$ and the group $Q=G/O_2(G)$. Fix $T\in\operatorname{Syl}_2(Q)$, of order $2^j$. Choosing images of generators gives at most $2^{jd}$ ways to specify $S\to T$. Its kernel $P$ has order $2^n$ for $n=a-j$. The map fixes the marked restriction of the extension, its outer action, and the action of $T$ on $V=P/\Phi(P)$.

Put $k=\dim V$. Averaging over the odd index splits any ambient $Q$-module realizing the specified restriction off the induced module of dimension $hk$. By Krull-Schmidt it suffices to choose the multiset of indecomposable summands. The sole one-dimensional type is trivial. There are at most $hk/2$ nontrivial types available, of which at most $k/2$ can be used with multiplicity. The remaining trivial multiplicity is fixed. Thus there are at most $(3(h+1))^{k/2}$ module types. This follows from the binomial bound on multisets and $\binom{u}{v}\le(eu/v)^v$, maximizing $v\log(e(h+1)k/(2v))$ at $k/2$. The case $k<2$ gives one type.

Two equivalent ambient actions with exactly the same restriction to $T$ are conjugate by its linear centralizer. Put $q=\dim V_T$, the number of module generators by Nakayama's lemma. The centralizer has at most $2^{kq}$ elements. The cohomological five-term sequence for $P\lhd S$ gives $q\le d-d(T)+\dim H^2(T,\mathbb F_2)\le d+j(j-1)/2$. For the last inequality use a minimal-generator presentation of $T$ with at most $d(T)(2j+1-d(T))/2$ relators. Also $q\le k$. [Rank presentation and five-term sequence](assets/all_groups_odd_part_at_least_seventeen.md)

The kernel of the map from $\operatorname{Out}(P)$ to its Frattini action is a 2-group of size at most $2^{k(n-k)}$. A characteristic central 2-series refines the lifting problem into abelian stages. For a fixed restriction on $T$, two lifts at a stage of kernel $M$ differ by a 1-cocycle whose restriction is zero. Restriction on $H^1$ is injective, so the difference is one of at most $|M|$ coboundaries. For a fixed outer action, the extension classes, when nonempty, form a torsor under $H^2(Q,Z(P))$. The prescribed restriction to $T$ leaves at most one class, again by injectivity. Both injections follow because restriction followed by transfer multiplies by the odd index. [Brown, equation 3.12](https://pi.math.cornell.edu/~kbrown/papers/cohomology_hangzhou.pdf) · [Fixed-Sylow encoding](assets/all_group_moderate_odd_part.md)

With $c=\lceil\log_2(3(h+1))\rceil/2$, the total exponent over this pair is at most
$$
 jd+\min\{n(n+c),\ (n+d+j(j-1)/2+c)^2/4\}.
$$
The first bound uses $q\le k\le n$. The second maximizes a quadratic over $k$. We may multiply by a rank bound and add over $d$, or use $d\le a$ and multiply by a total binary group count.

## The quotient census for odd parts at most 1023

The classification order formulas give $2|\operatorname{Aut}(T)|_2\le |T|_{2'}^{6/5}$ for each nonabelian simple group $T$. The cited proof treats odd defining characteristic by the valuations of $q^i\pm1$, treats characteristic two by the product of the odd order factors, and checks the alternating, sporadic and exceptional small cases separately. The graph automorphism factor has 2-part at most two, including triality. A simple factor with odd part at most 1023 therefore has order below $2^{21}$. Breuer's complete catalogue through $10^9$ contains all required orders and outer orders. It includes both groups of order 20160. [Simple balance proof](assets/simple_order_balance.md) · [Byott, Tables 1 to 4](https://nyjm.albany.edu/j/2015/21-40p.pdf) · [Breuer, simple groups by order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html) · [Simple-group catalogue calculation](simple_census.py)

Write $R=\operatorname{Rad}(Q)$. The socle of $Q/R$ has at most two simple factors since $15^3>1023$. Its centralizer is trivial, so $Q/R$ is the inverse image of a subgroup of its outer group. If the outer group has order $o$ and the socle has index $i$ in $Q/R$, the outer group has at most $o^{\Omega(i)}$ subgroups of order $i$, by padded generators. The outer group includes the factor $2!$ for a pair of equal simple factors. Since $O_2(R)=1$, its Fitting subgroup has odd order, and conjugation embeds $R/F(R)$ in $\operatorname{Out}(F(R))$. Consequently, with $2^t l=|Q/R|$ and $l$ odd,
$$
 t\le j\le t+\sum_{p\mid h/l}v_2(|\operatorname{GL}(v_p(h/l),p)|).
$$
The fixed-radical-quotient recurrence bounds the count for every candidate $j$ and every quotient order. Its base assigns one to each allowed rank profile at the chosen quotient. To add an irreducible elementary normal group of size $p^u$, there are at most $|H|$ module types for the previous group $H$, and only one in dimension one over the binary field. For a Sylow $p$-group of $H$ of rank $e$ and order $p^t$, lift a minimal generating set to its preimage. If the rank increases by $s$, the values of its relators on those lifts lie in the $(u-s)$-dimensional intersection of the new elementary normal subgroup with the Frattini subgroup of that preimage. That intersection has ${u\brack s}_p$ choices. Recording the at most $e(2t+1-e)/2$ relator values determines the restricted extension. Injectivity of restriction in degree two then bounds the entire extension count. Summing these transitions gives the integer bound $C(h,j)$ for candidate $Q$. The census gives 59 eligible odd parts from 15 through 1023. Below 128 they are exactly 15, 21, 45, 63, 75 and 105. [Catalogue and quotient recurrence](assets/nonsolvable_small_odd_shells.md) · [Explicit recurrence](assets/fixed_radical_quotient.py)

## Counting over a fixed normal binary kernel

For $h=15,21$, the socle of $Q/R$ already contains all odd factors, so $R=1$. There are respectively two possible $Q$, namely $A_5,S_5$, or $\operatorname{PSL}_2(7),\operatorname{PGL}_2(7)$. Each has an involution and an odd generator of order 3, 5 or 7. For $S_5$ take the product of its two ATLAS generators as the generator of order five. The Sylow 2-groups in this order are $V_4,D_8,D_8,D_{16}$, with subscripts denoting group orders. They have three-relator presentations. In the two linear groups over 7 one can see the dihedral groups from the nonsplit torus of order eight and Frobenius inversion, intersecting with the determinant-square subgroup. [ATLAS, $A_5,S_5$](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A5/) · [ATLAS, the two groups over 7](https://brauer.maths.qmul.ac.uk/Atlas/lin/L27/L27.html)

For a kernel $P$ of size $2^n$ and rank $d$, the odd generator has an odd lift by Schur-Zassenhaus. Relabel $P$ to put its action in a fixed Sylow subgroup of $\operatorname{Aut}(P)$. Its size is at most $2^{3d/2}$ because the $p$-valuations in $\operatorname{GL}(d,2)$ for $p=3,5,7$ are at most $3d/4, 5d/16, 7d/18$ respectively, by summing the valuations of $2^i-1$. An involution lift acts on the Frattini quotient as $I+N$, where $N^2=0$. Choose its rank-$k$ image and a map from the quotient by the image to the image. Each rank allows at most $4\cdot2^{2k(d-k)}$ possibilities, and lifting to $P$ costs at most $2^{d(n-d)}$. We use
$$
 I(n,d)=d(n-d)+\lceil d^2/2\rceil+\lceil\log_2(d+1)\rceil+2
$$
bits for this generator. Fixing the outer action leaves at most $|Z(P)|^r\le2^{rn}$ groups when its Sylow 2-group has an $r$-relator presentation, by the $H^2$ torsor, injection to the Sylow group, and the relator count. Thus the cost for each possible $Q$ at $h=15,21$ is at most $3n+\lceil3d/2\rceil+I(n,d)$. This avoids any dependence on values of commutator relators in the lifted presentations.

For $h=45,63$, the same argument uses $r=j(j+1)/2$ from a polycyclic presentation of the Sylow 2-group. When $R=1$, $Q$ is an almost simple overgroup of $A_6$, or $Q=\operatorname{PSL}_2(8)$, respectively. In the first case the outer group of $A_6$ is $C_2^2$, and all five intermediate groups have a generating pair containing an involution. In the second case the outer order is three and cannot divide the overgroup index here. The group has an involution and an element of order three as generators. [ATLAS, $A_6$ and all its overgroups](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A6/) · [ATLAS, $\operatorname{PSL}_2(8)$](https://brauer.maths.qmul.ac.uk/Atlas/lin/L28/L28.html)

When $R\ne1$, $Q/R$ is one of the four groups for $h=15,21$. Its radical has odd part three and trivial 2-core. Its Fitting subgroup must be $C_3$, which is self-centralizing in $R$. It follows that $R=C_3$ or $S_3$. In the second case, the normal $S_3$ splits as a direct factor because it is centerless and complete. In the first case an involution in the quotient has an involution lift, by Schur-Zassenhaus. Consequently $Q$ is generated by one involution, at most one further unrestricted generator for $R/C_3$, and at most two commuting odd elements. To choose these last elements, lift an odd generator of $Q/R$ together with the generator of the normal $C_3$. If the odd generator has order three, the Sylow 3-subgroup of its preimage has order nine and is abelian. If its order is five or seven, take an element of that order, which centralizes the normal $C_3$. The odd subgroup splits upon lifting from $Q$ to $G$. Two actions of the same odd prime power can be put simultaneously into one Sylow subgroup. For different primes first normalize one action, then normalize the other inside its centralizer. In total they use at most $3d$ bits. At the minimum possible $j$, namely 2 for $h=45$ or 3 for $h=63$, the extra generator for $R/C_3$ is unnecessary, and the radical-free possibility for $h=63$ also has an odd second generator. Outside those minima use at most $nd$ bits for an arbitrary extra generator. These estimates apply to every quotient counted by $C(h,j)$, without assumptions about the Schur multiplier or splitting of the extension by $C_3$.

For $h=75,105$, put $F=F(R)$. The socle catalogue gives $Q/R=A_5,S_5$ for 75. For 105 it adds $\operatorname{PSL}_2(7),\operatorname{PGL}_2(7)$. The leftover odd part is one prime $p=5$ or 7. Hence $F=C_p$, and $R/F$ embeds in the cyclic group $\operatorname{Aut}(F)$ as a 2-subgroup. Choose generators $x,z$ of $Q/R$ with $z$ of order $q=5$ for $A_5,S_5$ and $q=3$ for either group over 7. If $p=q$, a Sylow $p$-subgroup over $\langle z\rangle$ is abelian of order $p^2$, contains $F$, and surjects onto $\langle z\rangle$. If $p\ne q$, a lift of order $q$ centralizes $F$ since $q\nmid p-1$ in the chosen cases. Thus two commuting odd generators, a lift of $x$ and one generator above $R/F$ suffice. At $j=2$, $4\mid |Q/R|$ forces $R=F$, leaving only one arbitrary generator. The exponent is at most $3d+nd+j(j+1)n/2$ at $j=2$ and $3d+2nd+j(j+1)n/2$ otherwise. The sum over $Q$ uses the general census $C(h,j)$. [ATLAS, alternating groups](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A5/) · [ATLAS, linear groups over 7](https://brauer.maths.qmul.ac.uk/Atlas/lin/L27/L27.html)

## A single shell estimate for all larger odd parts

The following estimate applies to $b\ge11$ across the whole interval. Put $x=a+b$, $\rho=84/53<\log_2 3$, $\gamma=9/4<\log_2 5$, and
$$
 C_b=\max\left\{\frac{(b-\gamma)^3}{\rho^2}+\gamma,\
                  \rho+\frac{(b-\rho)^3}{\gamma^2}\right\}.
$$
There are two distinct odd primes. Choose one at least five, with logarithmic mass $u$. The odd cubic term is at most $(b-u)^3/\rho^2+u^3/\gamma^2$. The maximum on $[\gamma,b-\rho]$ is at an endpoint.

For a fixed radical-free quotient $D$, the fixed-rank induction gives the upper exponent
$$
 T(N,\boldsymbol d)=\sum_p\log_2p\left[e_pd_p(e_p-d_p)/2+e_p^2/4+e_p/2\right]+X^2/3+3X,
 \qquad X=\log_2N.
$$
This follows from the rank-gain recurrence above. The cubic difference covers the lifted relator choices, the prime-square and linear differences cover the Gaussian factor, and the change in $X^2/3$ covers $\log_2|H|$ when the module count can exceed one. The linear $3X$ pays for summing the choices of prime, dimension and rank gain, since $\sum_{p,r}(r+1)p^{-3r}<1$. One can subtract $D_0(X_D)=X_D^2/3+15X_D/4+1/2$ throughout, where $X_D=\log_2|D|$. At the base there is just the fixed quotient, and $\sum_p(\log_2p)e_p^2\ge X_D+2$ since $4\mid |D|$. All subsequent steps use differences of the potential. [Induction calculation](assets/radical_large_odd_part.md) · [Base subtraction](assets/nonsolvable_large_shells_tighter.md)

For $s=\lceil\log_2|D|\rceil$, we bound the number of possible quotients weighted by $2^{-D_0(X_D)}$. A socle with $t$ simple factors has size $2^\ell$, with $59t/10\le\ell\le s$. The ceilings $e_i$ of the logarithms of its simple factors are at least six and sum to at most $69s/59$. There are at most $2^{1+69s/118}$ such ordered lists, because $\sum_{j\ge6}2^{-j/2}<1/2$. The equal-order theorem allows two nonisomorphic nonabelian finite simple groups of the same order only in the pair $\operatorname{PSL}_4(2)\cong A_8$ and $\operatorname{PSL}_3(4)$, or in the pair $\Omega_{2r+1}(q)$ and $\operatorname{PSp}_{2r}(q)$ for $r\ge3$ and odd prime powers $q$. Thus each order admits at most two simple types. For a fixed list there are at most $\prod_i 2^{e_i+1}\le2^{79s/59}$ simple type assignments. Thus $2^{2s+1}$ bounds the socle choices. Two-generation of simple groups gives $|\operatorname{Out}(\operatorname{soc}(D))|\le2^\ell t!$. Specifying generators of a subgroup of this outer group costs at most $(s-\ell)(\ell+\log_2(t!))$ bits. Let $W(s)$ be the maximum of this quantity for $1\le t\le10s/59$ and $59t/10\le\ell\le s$. The concave quadratic in $\ell$ is maximized at its vertex clipped to the interval. Thus one can use
$$
 L_0(x)=\left\lceil\log_2\sum_{s=6}^{x}
 2^{\max(0,\lceil 2s+1+W(s)-D_0(s-1)\rceil)}\right\rceil .
$$
The computation rounds $\log_2(t!)$ upward before optimizing. [Kimmerle, Lyons, Sandling and Teague, Theorem 5.1](https://doi.org/10.1112/plms/s3-60.1.89) · [Guralnick and Kantor, two-generation](https://pages.uoregon.edu/kantor/PAPERS/gkfinal.pdf)

The odd rank profiles cost at most $b/3$ bits, since $e^3\le3^e$ for every positive integer $e$. There are at most $a$ even ranks. Maximizing each $e_pd_p(e_p-d_p)/2$ and applying the cube and square estimates gives the following bound at any fixed order, with $k=a$:
$$
 A(j,b;k)=j^3/8+C_b/8+(j^2+b^2/\rho)/4
 +(j+b)^2/3+7(j+b)/2+b/3+\lceil\log_2 k\rceil+L_0(k+b),
 \qquad j=a.
$$
It also bounds counts at the quotient order $2^jh$ for $k\ge j$. For the outer action on a fixed Sylow subgroup use $c\le(b+2)/2$ and $d\le a$ in the fixed-Sylow argument. Set $u=\min(a,\lfloor8b/5-3/2\rfloor)$. Indeed $O_2(Q)=1$ gives $|R|_2\le |R|_{2'}^{8/5}$ by the Fitting action. The simple balance inequality gives $|Q/R|_2\le|Q/R|_{2'}^{6/5}$ after accounting for repeated components via $(t!)_2\le2^t$. Since $|Q/R|_{2'}\ge15$, the saving in the exponent is $(2/5)\log_2 15>3/2$. Also $j\ge2$ by nonsolvability. Holding $k=u$, the expression
$$
 A(j,b;u)+ja+(a-j)^2+(a-j)(b+2)/2
$$
is convex in $j\in[2,u]$. Its maximum is at an endpoint. Compare the direct absolute exponent $A(a,b;a)$ with the upper binary group exponent at $a$ plus the larger endpoint value and $\lceil\log_2(u-1)\rceil$. This gives one comparison across the finite intervals of the shell estimates. [Fitting and simple balance bounds](assets/simple_order_balance.md)

The balance calculation uses 27 triples of binary valuation, outer binary valuation and odd part for the sporadic simple groups and the Tits group. The largest ratio $2|\operatorname{Aut}(T)|_2/|T|_{2'}$ in that table is $8192/8775$ for the Tits group. [ATLAS, sporadic group pages](https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/) · [ATLAS, Fischer group of degree 24](https://brauer.maths.qmul.ac.uk/Atlas/spor/F24/) · [ATLAS, Tits group](https://brauer.maths.qmul.ac.uk/Atlas/v3/exc/TF42/)

## Cumulative bounds for small odd parts and shells

The following estimates bound cumulative counts at their respective cutoffs. The pointwise comparison uses the six small exceptional families and the large shell estimate above.

In the odd-part-21 presentation count, the rank-$k$ action and the square relator jointly give an exponent $2k(d-k)-k$. At $k=\lfloor d/2\rfloor$ the value is $d(d-1)/2$. Moving down by $t$ lowers the exponent by $2t^2-t$ for even $d$ and $2t^2+t$ for odd $d$. Summation therefore costs less than one bit beyond the maximum. The 7-adic valuation bound costs at most $7d/6$ bits and the 3-adic one at most $6d/5$ bits. After including the lifted action and the two or three unmarked relators one obtains the stated two exponents $d^2/2+d(n-d)+2d/3+2n+3$ and $d^2/2+d(n-d)+7d/10+3n+3$. The command `python3 -B assets/pointwise_middle_102.py` prints the minimum gap $144997/27$ at $m=86$ for $86\le m\le331$. [Odd-part-21 proof and rational calculation](assets/nonsolvable_cofactor_twenty_one.md)

In the cumulative middle-shell comparison the absolute estimate maximizes the binary cubic term at $d=a/2$ and uses the same fixed-quotient rank induction. Its fixed-Sylow bound counts the exact action on the Sylow restriction, including the extension class. There are $2^{b-2}$ candidate odd parts per shell and fewer than $m^2$ shells, giving the cumulative comparison. The command `python3 -B assets/pointwise_middle_102.py` prints a minimum margin $604871/11760>7$ across $102\le m\le330$. The odd-part-15 estimate for $57\le m\le330$ adds both marked extensions with the exponent $n^2/2+13n/4+4$ before comparison. [Odd-part-15 estimate](assets/nonsolvable_middle_shells.md#odd-part-15-and-the-infinite-tail) · [Cumulative shell proof](assets/nonsolvable_middle_shells.md) · [Combined output](pointwise_middle_102.log)

## Small binary ranks

If a binary group $P$ of rank $d$ and order $2^n$ has $n>d$, its nontrivial normal subgroup $\Phi(P)$ meets $Z(P)$ nontrivially. A central subgroup of order two in this intersection therefore gives a quotient of the same rank. At $n=d+1$ the group is a central extension of its elementary Frattini quotient by $C_2$. Normalize the alternating commutator form by its rank, with at most $\lfloor d/2\rfloor+1$ choices. Lifting a basis leaves at most $2^d$ choices of squares. With the marked central generator these data give a presentation with normal forms of length at most $2^{d+1}$. Thus they count every group in question.

Define $K(d,d)=0$, $K(d+1,d)=d+\lceil\log_2(\lfloor d/2\rfloor+1)\rceil$ and
$$
 K(n,d)=K(n-1,d)+R(n-1,d),\qquad n>d+1.
$$
Here $R(t,d)$ is the published multiplier bound evaluated in the central quotient calculation, an upper bound for $\dim H^2(P,\mathbb F_2)$ at order $2^t$ and rank $d$. The central quotient argument proves $g_d(2^n)\le 2^{K(n,d)}$. The endpoints $d=1,n$ give one group each. The computation uses this recurrence through $n=26$. It uses the separate defining-commutator fixed-rank table for $19\le n\le63$ and the total binary table where available. The elementary bound $2^{nd(n-d)/2}$ is available at every rank. These are the only binary counting inputs. [Multiplier calculation](mixed_finite.md) · [Relator implementation](mixed_finite.py) · [Fixed-rank binary bounds](fixed_rank_tables.md) · [Total binary bounds](finite_binary_tables.md)

## Arithmetic and early exponents

The computation bounds each sum of exponentials by its largest term times the next power of two above the number of terms. It enumerates all $a\ge2$ and odd-part shells through $a+b=330$, with the finite catalogue for $h\le1023$. The margin is the lower exponent minus the upper exponent. The output of `python3 -B nonsolvable_middle.py` gives the following minimum margins for $28\le m\le330$. [Computation](nonsolvable_middle.py) · [Integer output](nonsolvable_middle.log)

| Odd part | Margin in bits | Target exponent at minimum |
| --- | ---: | ---: |
| 15 | 19 | 28 |
| 21 | 122 | 182 |
| 45 | 102 | 28 |
| 63 | 118 | 28 |
| 75 | 101 | 28 |
| 105 | 78 | 76 |
| Remaining odd parts below 1024 | 64 | 28 |
| Odd parts above 1024 | 28 | 41 |

For $19\le m\le28$ and $h=15,21$, the same rank recurrence alone suffices with the ATLAS marked-generator weights. More precisely, for the quotient of size in $(2^{b-1},2^b)$, normalize an odd lift into a fixed Sylow subgroup. The weighted involutions on the Frattini quotient are counted exactly by
$$
 W(d)=\sum_{k=0}^{\lfloor d/2\rfloor} {d\brack k}_2
       \prod_{i=0}^{k-1}(2^{d-k}-2^i)\,2^{d-k}.
$$
The image of the square of an involution lift is fixed by it. For rank $k$, this allows $2^{n-k}$ values of its square. The remaining $c-1$ unmarked relators each have at most $2^n$ values. Thus the weight for one kernel is $|\operatorname{GL}(d,2)|_p W(d)2^{d(n-d)+cn-d}$. Use $\langle a,b\mid a^2,b^3,(ab)^5\rangle$ for $A_5$ and $\langle a,b\mid a^2,b^4,(ab)^5,[a,b]^3\rangle$ for $S_5$. Use $\langle a,b\mid a^2,b^3,(ab)^7,[a,b]^4\rangle$ for $\operatorname{PSL}_2(7)$ and $\langle a,b\mid a^2,b^3,(ab)^8,[a,b]^4\rangle$ for $\operatorname{PGL}_2(7)$. For $A_5$ and $\operatorname{PSL}_2(7)$, Schur-Zassenhaus gives lifts $\tilde b$ and $\widetilde{ab}$ of the same odd orders as $b$ and $ab$ in the preimages of the cyclic subgroups $\langle b\rangle$ and $\langle ab\rangle$. Choose these lifts independently and set $\tilde a=\widetilde{ab}\,\tilde b^{-1}$. Both odd power relators then evaluate to the identity, and $\tilde a^2$ lies in the fixed subgroup of the action of $\tilde a$ on the kernel. For $S_5$ an odd lift of $ab$ fixes the order-five power relator. For $\operatorname{PGL}_2(7)$ an odd lift of $b$ fixes the order-three power relator. The tuples $(b,p,c)$ are $(6,5,1),(7,5,3)$ at 15 and $(8,7,2),(9,3,3)$ at 21. The prescribed conjugation actions and relator values present a group of order at most $|P||Q|$ mapping onto the given extension, proving this count. [ATLAS, alternating presentations](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A5/) · [ATLAS, linear presentations](https://brauer.maths.qmul.ac.uk/Atlas/lin/L27/L27.html)

The early check sums the two quotient choices for each fixed group order. It uses $\min(K(n,d),nd(n-d)/2)$ and the integer floor logarithm of the largest of five Higman ratios with rank within two of $\lfloor2m/3\rfloor$. The early rows from `python3 -B nonsolvable_middle.py` give minimum margins over $m=19,\ldots,27$ of 39 bits at odd part 15 and 165 bits at odd part 21. At $m=28$ the corresponding margins are 21 and 309 bits. This early calculation uses neither binary table. [Integer output](nonsolvable_middle.log)
