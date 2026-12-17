# The odd parts nine and fifteen in the tail comparison

## A joint bound for odd parts nine and fifteen

Write $J(m)=2m^3/27-4m^2/9+2m/9-2$. For $m\ge99$, the number of groups of order $2^a h<2^m$ with $h\in\{9,15\}$, summed over both odd parts and all $a$, is less than $g(2^m)/256$. We have $a+4\le m$ in both cases.

### Counting extensions

Put $P=O_2(G)$ and $Q=G/P$. For solvable $G$ the [quotient census](assets/solvable_cofactors_9_15.md#the-quotient-and-its-modules) gives at most $2+16^2+8^2$ possibilities for $Q$. In the nonsolvable case a nonabelian simple factor consumes both odd primes by Burnside's two-prime theorem, so $h=15$. The solvable radical of $Q$ is a 2-group and hence trivial. Its socle is simple. Conjugation on the Sylow 2-subgroups of this simple group is faithful and has degree at most 15. The 2-part therefore divides $(15!)_2=2^{11}$. The [simple group census](chief_terminals.md) through order $15\cdot2^{11}=30720$ leaves only $A_5$ at odd part fifteen. Hence $A_5\le Q\le S_5$. Fewer than $2^9$ quotients suffice. For $T\in\operatorname{Syl}_2(Q)$ we have $|T|=2^j$ with $j\le4$, rank $r\le2$ and $\dim H^2(T,\mathbb F_2)\le r+1$. Indeed each noncyclic $T$ has a cyclic subgroup of index two, including $V_4$ and the dihedral group of order eight in the two added cases. The order of a generator of this cyclic subgroup, the square of a coset representative and its conjugation action give three relators.

Fix a Sylow 2-group $S$ of order $2^a$ and rank $d$. A mark $S\twoheadrightarrow T$ costs at most $jd$ bits and fixes the restriction of the extension. Let $V=P/\Phi(P)$ have dimension $k$. By the [induced module argument](solvable_mixed_orders_33_330.md#marked-sylow-and-fixed-kernel-counts), a fixed restriction to $T$ allows at most $(3(h+1))^{k/2}\le2^{3k}$ module types. Indeed odd-index averaging splits $V$ off its induced restriction. In a Krull–Schmidt decomposition of the induction, choose at most $\lfloor k/2\rfloor$ of at most $\lfloor hk/2\rfloor$ summands of dimension at least two. The remaining dimension specifies the number of trivial summands. Padding with dummy positions and using the binomial bound gives the stated count.

Write $u=\dim V_T$. The five-term sequence gives $u\le d-r+\dim H^2(T,\mathbb F_2)\le d+1$. The [marked Sylow count](assets/solvable_cofactors_9_15.md#counting-above-a-fixed-sylow-2-subgroup) costs $uk$ bits for the linear centralizer and $k(a-j-k)$ for the outer lifts. Restriction to $T$ determines the extension class for each outer action. These steps use only the odd index and the bounds on $T$, so they apply to both additional quotients. The absolute exponent above $S$ is at most
$$
 9+jd+k(d+4+a-j-k)
 \le 9+jd+(a+d+4-j)^2/4
 \le C(a,d)=9+(a+d+4)^2/4.
$$
The last difference is $j(2(a-d+4)-j)/4\ge0$. With $A_S$ the image of $\operatorname{Aut}(S)$ on $S/\Phi(S)$, the same mark-stabilizer argument gives exponent $C(a,d)+2d$ for the count multiplied by $|A_S|$, since the shear cost is at most $r(d-r)$.

### Absolute and relative comparisons

Put $D=d(d+1)/2$, $w=a-d$. Use the relative comparison whenever
$$
 d\ge20,\quad a\le2d,\quad D\ge2w+4,\quad 4(D-2w-4)\ge C(a,d)+3d.
$$
The [central extension comparison](assets/frattini_extension_comparison.md) with four new dimensions bounds the sum at fixed $(a,d)$ by $2^{-d}g(2^{a+4})$. Each $d$ permits at most $d+1$ such $a$. By doubling, the total relative fraction is at most $\sum_{d\ge20}(d+1)2^{-d}=22/2^{19}$.

For all remaining pairs with $a\le264$, set $m_0=\max(99,a+4)$. Take the minimum of the [elementary rank bound](assets/odd_order_comparison.md#a-bound-by-frattini-rank-for-prime-powers) $ad(a-d)/2$ and both [binary table bounds](finite_binary_tables.md) where defined. Divide column two by four in the [ordinary table](assets/unweighted_finite_kernels.tsv) and the [refined table](assets/unweighted_map_depth_finite_kernels.tsv). Subtracting this minimum and $C(a,d)$ from $\lfloor J(m_0)\rfloor$ leaves at least $1931/4$ bits, attained at $(a,d)=(95,56)$. There are fewer than $2^{18}$ cells. Their fraction is below $2^{-464}$.

Suppose $a\ge265$ and put $x=d/a$. At $x\ge57/100$ the relative test always holds. The difference $4(D-2w-4)-C(a,d)-3d$ increases in $d$ there and exceeds 434 at $a=265$ and $x=57/100$. For smaller ranks we use three absolute estimates.

1. If $x\le1/6$, the elementary exponent $ad(a-d)/2$ is at most $5a^3/72$. Adding $C(a,a/6)$ gives less than $J(a+4)-a$.
2. For $1/6\le x\le57/100$, put $W=ad-d^2/2+13$. Then $C(a,d)-W\le J(a+4)-J(a+3)$. By convexity it suffices to check both endpoints in $x$. The [weighted strict nonsaturation bound](assets/low_rank_strict_nonsaturation.md) gives the desired total exponent $J(a+4)-a$ for the strictly nonsaturated nonabelian Sylow groups since $57/100<5/8$.
3. For the other Sylow groups in the same rank interval, the [saturated and endpoint estimate](assets/low_rank_saturated.md) bounds the number of such nonabelian Sylow groups by $2^{2a^3/27-4a^2/9-1}$. There are at most $2^a$ abelian types. Each of these exponents plus $C(a,57a/100)$ is below $J(a+4)-a$.

The [arithmetic check](assets/joint_nine_fifteen.py) verifies the polynomial inequalities using forward differences through order three at $a=265$. Each polynomial has degree at most three and nonnegative coefficients in the basis $\binom{a-265}{i}$. Even allowing $a+1$ ranks for each of the four contributions gives a fraction at most $4\sum_{a\ge265}(a+1)2^{-a}=4\cdot267/2^{264}$. Adding the three fractions gives less than $1/256$.

## Separate estimates for the finite comparisons

The strict low-rank estimate used for the nonsolvable case holds from kernel exponent 108. The corresponding solvable estimate holds from Sylow exponent 265. Both follow from the finite presentation counts below. The solvable module argument also holds when a lift of a field automorphism has a nontrivial power in its kernel. The resulting cumulative fractions are below $1/32$ for solvable groups from $m=99$ and below $1/4$ for nonsolvable groups from $m=132$, using the finite kernel and saturated estimates cited in those comparisons. [Solvable comparison](assets/solvable_cofactors_9_15.md) · [Nonsolvable comparison](assets/nonsolvable_cofactor_fifteen.md)

## A finite presentation estimate without a size cutoff

In this presentation count $h$ is the Sims rank minus one, $u$ is its ratio to $n$, and $a$ below is a half-rank threshold. The joint estimate above uses $h$ for the odd part, $u$ for a coinvariant dimension and $a$ for the Sylow exponent.

Let a nonabelian 2-group have order $2^n$, Frattini rank $d$, second lower central layer rank $M$, and Sims rank $h+1$. Assume strict nonsaturation, so $4\le h\le M<\binom h2$. Set $C=\binom d2$, $w=n-d-M$, $x=d/n$, $y=M/n$, $z=w/n$ and $u=h/n$. For fixed presentation metadata, including the relative orders, the total power and commutator array cost in bits is at most

$$
n^3 B(x,y,z,u)
+4C+4Md+16d+5M
+\frac9{16}(n-d)^2+\frac{n^2-d^2}{2},
\qquad
B=\frac{1-x-u}{2}\bigl(x^2+u(1-x)\bigr)-\frac{uy(y-u)}2.
$$

An allowance of $(2n+2)\log_2 n+4n-1$ bits covers the sum over all metadata and breadths. This statement imposes no numerical lower bound on $n$.

To prove the map term, consider the image of the dual leading bracket in the binary space of alternating forms. The chosen defining pairs normalize its matrix, so its row space determines the map. The isotropic loci of the nonzero forms in this $M$-space cover every $h$-space by minimality of the core. A form of rank $2c$ has isotropic fraction at most $2^{-ch}\prod_{i=1}^c(2^i+1)$ by covering its symplectic quotient by Lagrangians. For $c=1$ this is $3\cdot 2^{-h}$. For $2\le c<h-1$ it is at most $3\cdot 2^{-\kappa(c)}$, where $\kappa(c)=ch-c(c+1)/2\ge h$. The product constant is less than three since $\prod_{i\ge1}(1+2^{-i})<\exp(\sum_{i\ge1}2^{-i})<3$. For $c\ge h-1$, Lemma 8.2 gives $1.72\cdot2^{-\binom h2}$. [Li and Qiao, Lemma 8.2](https://arxiv.org/html/2610.14509v3#S8.Thmtheorem2)

Put $\ell=\binom h2-M$. For $\ell\in\{1,2,3\}$ set $a=h-2$. The forms of half-rank above $a$ together cover less than $1.72/2<7/8$. For $\ell\ge4$, choose the least $a\in[1,h-2]$ with $\kappa(a+1)\ge M+4$, extending $\kappa$ constantly from $h-1$. There is such an $a$ because $\kappa(h-1)=\binom h2$. The forms above $a$ cover at most $3/16$. In either case the low forms account for more than $1/8$. Their span has dimension at least $h-4$, since a space of dimension at most $h-5$ covers at most $3/32$ by the per-form bound. The conclusion for $h=4$ is automatic.

We have $ha\le2M+8$. In the near case use $h(h-2)=2M+2\ell-h$. In the far case use $\kappa(a)<M+4$ and $\kappa(a)\ge ha/2$ if $a>1$. For $a=1$ use $h\le M$. Select $h-4$ independent low forms and extend to an arbitrary basis of the row space. Each low form has at most $2^{2ad+5}$ choices by Lemma 2.7(ii) if $a\le\lfloor d/2\rfloor$. If $a>\lfloor d/2\rfloor$, the entire form space has $2^C\le 2^{2ad}$ elements. The other basis vectors have at most $2^C$ choices each. This gives the leading count exponent $(M-h)C+4C+4Md+16d+5M$. [Li and Qiao, Lemma 2.7(ii)](https://arxiv.org/html/2610.14509v3#S2.Thmtheorem7)

The lifts of the first-layer commutator values cost at most $Cw$. The selected weight-two relations cost at most $((h+1)M-h(h-1)/2)w$ by strict flag growth. The remaining commutator relations cost at most $(h+1)w^2/2$ by summing products of distinct later layer sizes. On adding these costs to the map term, the cubic contribution is bounded by the following expression, which expands to $n^3 B$.

$$
(M+w-h)d^2/2+(hM-h^2/2)w+hw^2/2.
$$

Here $M+w-h\ge0$ permits replacing $C$ by $d^2/2$ in that term. The residual lift cost is $(M+h/2)w+w^2/2\le(3/2)(n-d)w-w^2\le9(n-d)^2/16$. Theorem 3.1 bounds the weight-one powers by $d(n-d)$. At later weights the sum of deeper power costs is bounded by the products of distinct layer sizes, and the within-layer cost for size $x_i$ is at most $x_i^2/2$. Their total is at most $(n-d)^2/2$. Finally, Proposition 2.5 gives $n^2 2^{2n}$ choices of integer parameters, $n^{2n}$ choices of defining data and $2^{n-1}$ relative-order arrays. Equation (81) gives at most $2^n$ breadth choices. Multiplication gives the claimed metadata cost. [Li and Qiao, Proposition 2.5](https://arxiv.org/html/2610.14509v3#S2.Thmtheorem5) · [Theorem 3.1](https://arxiv.org/html/2610.14509v3#S3.Thmtheorem1) · [Equation (81)](https://arxiv.org/html/2610.14509v3#S6.E81) · [Equation (128)](https://arxiv.org/html/2610.14509v3#S11.E128) · [Low-rank presentation calculation](assets/low_rank_strict_nonsaturation.md)

## Solvable groups and semilinear descent

Here $a$ again denotes the Sylow exponent. We write $C_{\rm sol}$ for the cost of this separate estimate to distinguish it from the joint cost $C$.

Put $P=O_2(G)$ and $Q=G/P$. The solvable Fitting subgroup $F(Q)$ has odd order and is self-centralizing. If its order were three or five, $Q/F(Q)$ would embed in a 2-group, contradicting the odd part of $Q$. Thus $Q=F\rtimes T$, where $F$ is $C_9,C_3^2$, or $C_{15}$ and $T\le\operatorname{Aut}(F)$ is a faithful 2-group. The corresponding ambient Sylow 2-groups are $C_2$, a group of order 16 with cyclic subgroup of index two, and $C_4\times C_2$. For the middle case, multiplication by $\mathbb F_9^\times$ and field conjugation give the required group of order 16. Each $T$ has at most two generators. Intersecting with the cyclic subgroup of index two gives the usual three-relator presentation for each noncyclic $T$ (the cyclic order, the square of a coset representative, and its conjugation on the cyclic generator). This proves the quotient census bound $2+16^2+8^2<512$ and $\dim H^2(T,\mathbb F_2)\le d(T)+1$.

Since $F$ is odd abelian, every simple binary $F$-module is a field $k$ generated by the values of a character. For a nontrivial $F$-type, the stabilizer $T_i$ of its Frobenius orbit acts semilinearly on its isotypic component. Write $K_i$ for the kernel of $T_i\to\operatorname{Aut}(k)$. For $C_9$ the nontrivial character orders are three and nine, and inversion acts nontrivially on each field. Thus both kernels are trivial. For $C_3^2$ there are four nontrivial types. The stabilizer in $\operatorname{GL}(2,3)$ of a nonzero character has order six, and the stabilizer of its sign pair has order twelve. Therefore $|K_i|\le2$ and $|T_i|\le4$. For $C_{15}$ the two faithful order-fifteen types have trivial kernels. The order-three and order-five kernels lie respectively in $C_4$ and $C_2$ by reduction of units. For each nontrivial $F$-type, $T_i$ is abelian and $K_i$ is cyclic.

Fix the $K_i$ representation by choosing the Jordan multiplicities of a cyclic generator acting on $k^b$. Let $k_0$ be the fixed field of $T_i$, $e=[k:k_0]$, and choose $\tau\in T_i$ inducing the $k_0$ Frobenius. If two extensions exist, call their operators $A,A'$. They commute with $K_i$, are semilinear for the same field automorphism, and have the same $e$th power, the fixed matrix representing $\tau^e\in K_i$. Set $E=\operatorname{End}_{kK_i}(k^b)$. Conjugation by $A$ defines a semilinear algebra automorphism $\theta$ of $E$ with $\theta^e=1$, since $A^e$ centralizes $E$. Finite-field descent identifies $E$ with $E_0\otimes_{k_0}k$, with $\theta$ acting on the field factor. The element $U=A'A^{-1}\in E^\times$ satisfies $U\theta(U)\cdots\theta^{e-1}(U)=1$.

The group of units of $E_0$ is a nonempty open subset of its affine space, hence smooth and geometrically connected. Lang's theorem supplies $X$ over the algebraic closure with $U=X\theta(X)^{-1}$. Multiplying the conjugates of this equality gives $\theta^e(X)=X$. Hence $X\in E^\times$ over $k$ and $A'=XAX^{-1}$. This proves uniqueness, including when $\tau^e$ acts nontrivially. For $e=1$ the $K_i$ representation already specifies the action. [Lang, *Algebraic Groups Over Finite Fields*](https://wstein.org/papers/bib/Lang-Algebraic_Groups_Over_Finite_Fields.pdf)

Components in a $T$-orbit are the induction of the representative isotypic component from $F\rtimes T_i$, by the direct-sum decomposition into its translates. Write $d_0=\dim(P/\Phi(P))$. Each Jordan block size is at most $|K_i|$, so on a fixed $d_0$-dimensional binary $T$-module the nontrivial parts have at most $(d_0+1)^8$ types. Indeed the sums of $|K_i|$ are bounded by $2,8,8$ in the three cases. Krull-Schmidt cancellation recovers the trivial $F$-part from the full restriction to $T$.

For a fixed Sylow subgroup $S$ of order $2^a$ and rank $d$, a marked projection $S\to T$ fixes $P$ and the restricted extension. Write $j=\log_2|T|$ and $v=\dim(P/\Phi(P))_T$. The five-term sequence gives $v\le d-d(T)+\dim H^2(T,\mathbb F_2)\le d+1$. Nakayama's lemma bounds the module centralizer by $2^{v d_0}$. For each fixed linear action, the exact lifts to outer actions with the prescribed $T$ restriction number at most $2^{d_0(a-j-d_0)}$. Indeed the kernel on the Frattini quotient is a 2-group of at most that size. On each characteristic elementary abelian layer $L$ two lifts differ by a cocycle zero on $T$. Odd-index restriction is injective on $H^1$, so there are at most $|L|$ choices. For each fixed outer action, injectivity on $H^2(Q,Z(P))$ leaves at most one extension equivalence class with kernel $P$, quotient $Q$, and the prescribed restricted extension class. [Fixed-Sylow encoding](assets/all_group_moderate_odd_part.md#a-fixed-sylow-encoding)

Multiplying by at most $2^{jd}$ marks and 512 quotients gives the exponent

$$C_{\rm sol}(a,d)=(a+d+1)^2/4+8\log_2(a+1)+9.$$

Indeed $jd+(a-j+d+1)^2/4$ is convex on $0\le j\le4$, and its value at four minus its value at zero is $2(d-a+1)\le0$ if $d<a$. If $d=a$, use $v,d_0\le a-j$ to get $ja+(a-j)^2\le a^2$. For the relative version, within a projection orbit let $U$ stabilize the mark and let $U_V$ be its action on $P/\Phi(P)$. Each fixed module type produces at most $[C_{\operatorname{GL}}(T):U_V]$ orbits. The kernel of $U\to U_V$ acts on $S/\Phi(S)$ by shears from $T/\Phi(T)$ into the image of $P$, of dimension $d-d(T)$. Thus the image of $U$ on $S/\Phi(S)$ has order at most $|U_V|2^{d(T)(d-d(T))}$. Its index in the full automorphism image is at most the size of the mark orbit. Summing orbit sizes recovers $2^{jd}$, and charging the full automorphism image costs at most $2d$ extra bits.

For $a\ge265$, $d\le a/2$ gives $C_{\rm sol}(a,d)\le3a^2/5$ using $\log_2(a+1)\le a/16$. The cubic presentation term is at most $a^3/16$ by the inequality after [equation (129)](https://arxiv.org/html/2610.14509v3#S11.E129). Indeed $(x-1/2)(x-u)\le0$ gives $B\le(x+u)(1-x-u)/4\le1/16$. The map and lift errors together are at most $(105/64)a^2+16a$, since $4x-2x^2+9(1-x)^2/16$ increases through $x=1/2$. The powers cost at most $a^2/2$ and the metadata cost at most $a^2/10$, using $265^{10}<2^{81}$ and decrease of $\log_2(a)/a$. After charging $C$, the difference between $2a^3/27$ and this upper bound, divided by $a^2$, is at least

$$\frac{5a}{432}-\frac{105}{64}-\frac{16}{a}-\frac12-\frac1{10}-\frac35.$$

It increases and equals $76073/457920>0$ at 265. Also $J(a+4)-a-2a^3/27=4a^2/9-7a/9-94/27>0$ there and thereafter, where $J(m)=2m^3/27-4m^2/9+2m/9-2$. This proves the required strictly nonsaturated contribution. The remaining solvable ranks use the stated saturated, weighted, and central Frattini bounds. The rational computation checks the finite sum and the numerical inequalities using those kernel bounds. The least finite gap of $673/8$ bits is checked by `python3 -B assets/pointwise_cutoff_331.py | diff -u pointwise_cutoff_331.log -` from `blueprint/`. [Solvable computation](assets/solvable_cofactors_9_15.py) · [Recorded output](pointwise_cutoff_331.log)

## Nonsolvable groups and the endpoint 108

For odd part 15 the cited simple-order bound and the classification give $G/O_2(G)=A_5$ or $S_5$. The solvable radical of this quotient has no odd divisor since a nonabelian simple factor already consumes 3 and 5. Its socle then consists of one simple factor with 2-part less than 16, which gives $A_5$. Conjugation embeds the quotient in $\operatorname{Aut}(A_5)=S_5$. All groups of odd part nine are solvable by Burnside's theorem. [Simple-order bound](assets/simple_order_balance.md) · [ATLAS, $A_5$](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A5/)

Let the normal kernel $P$ have order $2^n$, rank $d$, and put $x=d/n$. In either quotient mark a lift $Z$ of order five and a lift $X$ of the indicated involution. For $A_5$, choose a separate lift $Y$ of order three and put $X=ZY^{-1}$. The two coprime lifts exist by Schur-Zassenhaus. For $S_5$ the order-four generator lifts to $X^{-1}Z$. Relabeling $P$ puts the action of $Z$ into a fixed Sylow 5-subgroup of $\operatorname{Aut}(P)$. It embeds in $\operatorname{GL}(d,2)$, so the choices are at most $5^{v_5(|\mathrm{GL}(d,2)|)}\le2^{3d/4}$. The latter follows by summing $1+v_5(i)$ over $i\le\lfloor d/4\rfloor$ and using $5^5<2^{12}$.

On $P/\Phi(P)$ the action of $X$ is $1+N$ with $N^2=0$. For rank $k$, choosing its image and a map from the quotient to that image takes at most $4\cdot2^{2k(d-k)}$ choices. A fixed linear action has at most $2^{d(n-d)}$ automorphism lifts. The image of $X^2$ lies in $\ker N$, giving at most $2^{n-k}$ possibilities. The $A_5$ presentation requires no further relator values. The $S_5$ presentation has two more, at cost $2^{2n}$. The two automorphisms and lifted relators determine a group, since the presented group surjects onto every realization and has order at most $|P||Q|$. The sum over $k$ of $2^{2k(d-k)-k}$ is less than $2\cdot2^{d(d-1)/2}$ by completing the square at $\lfloor d/2\rfloor$. Thus the extension exponents are $(x-x^2/2)n^2+(1+x/4)n+3$ and $(x-x^2/2)n^2+(3+x/4)n+3$, respectively. [ATLAS presentations for both quotients](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A5/#presentations)

For $n\ge108$, $d/n<91/200$ and strict nonsaturation, apply the finite presentation lemma. The map error $4C+4Md+16d+5M$ is at most $(4x-2x^2)n^2+(5+9x)n$. The metadata coefficient is at most $\mu=979/5832$, since $\log_2 n/n\le7/108$ and $(2+2/108)(7/108)+4/108=\mu$. Add the extension, lift, and power terms to obtain the quadratic coefficient $E(x)=17/16+31x/8-39x^2/16$ besides $\mu$.

Subtract the target $J(n+6)-n$ for $A_5$ or $J(n+7)-n$ for $S_5$. The linear coefficient of the difference is identical for both, and $A_5$ gives the larger difference. With $N=108$ and an upper bound $b$ for $B$ satisfying $b<2/27$, the normalized difference is at most

$$H(x,b)=N(b-2/27)+E(x)+\mu-8/9+(37/9+37x/4)/N+11/(3N^2).$$

Indeed the cubic difference contributes a decreasing linear function of $n$ after division by $n^2$, and the positive inverse powers decrease as well. The following two intervals give a direct rational certificate.

1. For $0\le x\le29/100$, discard $-uy(y-u)/2$ in $B$. The remaining quadratic in $u$ increases through $u=x$ because its derivative there is $(1-4x+2x^2)/2>0$. Hence $b=x(1-2x)/2\le1/16$. The concave quadratic $H(x,b)$ has vertex $x=25039/95418$ and maximum $-420581/27480384$.
2. For $29/100\le x\le91/200$, completing the square in $u$ gives $b=S(x)=x^2(1-x)/2+(1-2x)^2/(8(1-x))$. Its second derivative is $1-3x+1/[4(1-x)^3]$. Consequently the second derivative of $H(x,S(x))$ is at least $108(1-3\cdot91/200+1/[4(71/100)^3])-39/8>31$. The maximum is at an endpoint. The respective values are $-60911457023/621108000000$ and $-111686535469/3814128000000$. The same convexity of $S$ gives $S(x)\le\max(S(29/100),S(91/200))<1/16$ as required.

Each upper bound already includes the global metadata allowance. This proves the comparison for strictly nonsaturated kernels with $d/n<91/200$ and $n\ge108$. The command `python3 -B assets/pointwise_cutoff_331.py | diff -u pointwise_cutoff_331.log -` from `blueprint/` checks the 455-cell comparison and the finite range below. [Comparison program](assets/nonsolvable_cofactor_fifteen.py) · [Recorded output](pointwise_cutoff_331.log)

For saturated and endpoint kernels with $d\le n/2$, the sufficient unweighted exponent is $2n^3/27+37n^2/72-49n/36-14/3$. Multiplying by 216 gives the integer target $16n^3+111n^2-294n-1008$. The saturated finite program uses this exact polynomial and the limit $\lfloor n/2\rfloor$ in its cofactor-fifteen mode. The computation covers all 157 exponents from 108 through 264. The saturated theorem applies from 265. For high ranks the two relative gains exceed $d/2$ at $d=50$ and their quotients by $d$ subsequently increase. The two high-rank sums together are below $1/32$, the small-kernel sum is below $1/32$, and the remaining geometric terms are at most $4\cdot2^{-107}$ of the target. In particular the total is below the stated $1/4$. [Saturated finite program](assets/low_rank_saturated_finite.cpp) · [Nonsolvable extension and rank estimates](assets/nonsolvable_cofactor_fifteen.md)
