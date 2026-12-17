# Binary leading-map bounds

Every leading-map exponent used by `map_cost` for orders through $2^{140}$ and by `map_bound4` through $2^{336}$ bounds the number of maps in its stated stratum. The same map bound applies at every allowed first breadth. The estimates below give a direct proof, including the numerical constants needed at small ranks. [Specialized C++](assets/map_depth_finite_kernels.cpp) · [Ordinary C++](assets/unweighted_finite_kernels.cpp) · [Finite counting argument](assets/low_rank_strict_finite.md)

## Normalization and incidence

Work over $\mathbb F_2$. Let $d$ be the Frattini rank, $h=s-1$ where $s$ is the Sims rank, $m$ the rank of the second layer, and $L=\binom d2$. Both routines require $h\le m<\binom h2$ and $h<d$, so $h\ge4$. The dual image $A$ of the leading map is an $m$-subspace of the alternating forms on $V=\mathbb F_2^d$. For each $h$-space $H\le V$, the bracket on $H$ misses a target direction by minimality of $s$. Hence some nonzero form in $A$ vanishes on $H$. Call this property hollowing. With the defining commutator positions fixed, evaluation there gives the identity matrix for the dual coordinate forms. Their ordered basis in $A$ is therefore determined by $A$. This is the reason the map count needs no target-basis factor. [Li and Qiao, Section 2.1](https://arxiv.org/html/2610.14509v3#S2.SS1) · [Proposition 7.2](https://arxiv.org/html/2610.14509v3#S7.Thmtheorem2)

Write $I_j$ for the fraction of $h$-spaces isotropic for one form of rank $2j$. A rank-two form has a two-dimensional support in $V^*$. An $H$ is isotropic precisely when its annihilator meets that support, or equivalently when $H$ lies in one of three hyperplanes. Each hyperplane contains at most a $2^{-h}$ fraction, by the Gaussian binomial ratio. Thus $I_1\le3\,2^{-h}$.

For general $j$, every isotropic space projects into a Lagrangian in the symplectic quotient. Its preimage has codimension $j$ and contains a fraction at most $2^{-jh}$. The number of Lagrangians is $\prod_{i=1}^j(2^i+1)$, by counting pairs of a Lagrangian and one of its nonzero vectors. Since $\prod_{i\ge1}(1+2^{-i})\le e<3$, this gives $I_j<3\,2^{-\kappa_h(j)}$, where $\kappa_h(j)=jh-j(j+1)/2$. We use this for $j<h-1$.

For $j\ge h-1$, [Lemma 8.2](https://arxiv.org/html/2610.14509v3#S8.Thmtheorem2) gives $I_j<(43/25)2^{-\binom h2}$. One can also verify the constant directly. Sample $h$ vectors independently and uniformly from $V$ with replacement. Conditional on their span having dimension $k$, the span is a uniform $k$-space. Its isotropy probability decreases with $k$ by sampling nested uniform subspaces. Hence the unconditional probability bounds $I_j$ from above. In symplectic coordinates the pullback of the form has matrix $\sum_{i=1}^j(x_i y_i^T+y_i x_i^T)$ for independent uniform vectors $x_i,y_i\in\mathbb F_2^h$. Orthogonality of the binary characters of the strict upper triangle gives its probability of being zero as

$$
2^{-\binom h2}\sum_{B\in\mathrm{Alt}(h,2)}2^{-j\operatorname{rank}B}.
$$

Indeed the character indexed by $B$ has mean $\mathbb E(-1)^{x_i^T B y_i}=2^{-\operatorname{rank}B}$ on each summand. The number of rank-$2v$ forms on a $D$-space is at most
$$
2^{2vD}/|\mathrm{Sp}(2v,2)|
=2^{v(2D-2v-1)}\bigg/\prod_{i=1}^v(1-4^{-i}).
$$
To see this, count surjections onto a fixed symplectic space modulo its symplectic group. The group order follows by choosing a symplectic basis one pair at a time. For $D=h$ and $j\ge h-1$, the $v=1$ contribution is at most $2/3$. For $v\ge2$ the product is at least $1-\sum_{i\ge1}4^{-i}=2/3$. The integers $v(2v-1)$ are distinct and at least six, so these contributions sum to at most $(3/2)\sum_{k\ge6}2^{-k}=3/64$. The total is at most $1+2/3+3/64=329/192<43/25$. In particular all ranks at least four have $I_j\le3\,2^{-(2h-3)}$. [Li and Qiao, Lemma 2.7(ii)](https://arxiv.org/html/2610.14509v3#S2.Thmtheorem7)

## Ordinary map count

Put $g=\binom h2-m$. For $g=1,2,3$ take $a=h-2$ and $q=h-4,h-2,h-1$, respectively. For $g\ge4$ take the smallest $a\in[1,h-2]$ with $\kappa_h(a+1)\ge m+4$, and put $q=h-1$. Such $a$ exists since $\kappa_h(h-1)=\binom h2$. Let $Q$ be the span in $A$ of all forms of rank at most $2a$. All forms outside $Q$ jointly cover at most $(43/25)2^{-g}$ in the first three cases and $3/16$ in the fourth. The latter uses that $\kappa_h$ increases up to $h-1$, followed by the saturated bound. If $\dim Q<q$, all its nonzero forms jointly cover less than $3\,2^{q-1-h}$, since every nonzero form has isotropic fraction at most $3\,2^{-h}$. The resulting four upper bounds are strictly below one. Thus $\dim Q\ge q$, including the vacuous case $q=0$.

For $a\le d/2$ one can encode any form of rank at most $2a$ in an upper exponent $B=a(2d-2a-1)+5$. In fact, additive constant two suffices because the powers $v(2d-2v-1)$ increase by at least one through $a$, and their coefficients are at most $3/2$. For $a>d/2$ use $L$ bits. In either case one may use the smaller available bound and $L$. Choosing $q$ independent forms and completing their span gives the map exponent
$$
qB+(m-q)(L-m)+2.
$$
Here $[D:k]_2<4\,2^{k(D-k)}$ follows from $\prod_{i\ge1}(1-2^{-i})\ge(1/2)(3/4)(1-\sum_{i\ge3}2^{-i})=9/32$. Applying the same Gaussian estimate directly to $A$ gives $m(L-m)+2$. Dropping this second option above $n=140$ only increases the bound. [Li and Qiao, equations (43) and (45)](https://arxiv.org/html/2610.14509v3#S2.SS5)

## The three near gaps

For $g\le3$ put $p=\min(h+2,m)$. The stratum $\dim Q\ge p$ gives $p$ independent low-rank choices. For a fixed $q\le k=\dim Q<p$, let $z$ be the dimension spanned by the rank-two forms of $A$. These forms are all in $Q$. Bound the $2^z-1$ nonzero elements of their span by the rank-two incidence bound, even if some of them have higher rank. Every element of $Q$ outside this span has rank at least four. Hollowing implies
$$
1\le (43/25)2^{-g}
 +(2^z-1)3\,2^{-h}
 +(2^k-2^z)3\,2^{-(2h-3)}.
$$
If there is no feasible $z$, the stratum is empty. Otherwise let $z_0$ be the least feasible integer. Choose $z_0$ independent rank-two forms, extend them to $k$ independent forms of rank at most $2a$, and complete to $A$. The extension exists since the low-rank forms span $Q$. The exponent is at most
$$
 z_0(2d+2)+(k-z_0)B+(m-k)(L-m)+2.
$$
The routine uses a loose $2d+2$ for rank two. Its ambient count is exactly $(2^d-1)(2^{d-1}-1)/3<2^{2d-2}$. There are at most $p-q+1$ strata including the last, so taking the maximum exponent and adding $\lceil\log_2(p-q+1)\rceil$ covers their union. Multiplication of the incidence inequality by $250\,2^{2h-3}$ gives exactly the constants $430,750,250$ in the C++. When $2a>d$, the specialized implementation returns another valid upper bound before this test.

## A common exterior factor

Write $m=h+b$, $x=2^h$ and $y=2^b$. This branch assumes $2h-m\ge13$, so $x\ge8192$ and $y/x\le1/8192$. Let $S$ be the rank-two forms in $A$. The other nonzero forms cover at most $24y/x$, so $|S|\ge(x/3)(1-24y/x)\ge3x/10$.

If disjoint rank-two support planes give a sum $c$, its rank is four and both planes lie in its four-dimensional support. Each possible first plane determines its form over the binary field and thus its partner. There are $[4:2]_2=35$ choices. Intersecting distinct support planes instead give rank-two sum, by writing both forms with their common exterior factor. Thus at most $35xy$ ordered pairs from $S$ have disjoint support. For some member of $S$, the number of distinct other members with intersecting support is at least $|S|-1-35xy/|S|\ge |S|-118y$. The subtracted one accounts for the diagonal pair. One of its three lines occurs in at least $(|S|-118y)/3\ge x/16$ support planes. Let $T$ contain all forms in $S$ through this line.

A support plane outside $T$ meets at most three planes from $T$. Its three lines each determine at most one plane together with the common line. Counting disjoint-support pairs in both orders gives
$$
2(|T|-3)|S\setminus T|\le35xy.
$$
Since $|T|-3\ge x/17$, we get $|S\setminus T|\le298y$. If the supports in $T$ span dimension at most $h$, extend their span to an $h$-space in $V^*$. Its $(d-h)$-dimensional complements make up a fraction at least $1/4$ of the Grassmannian, by the same Gaussian bound. Their annihilators are missed by every form in $T$. All other forms together cover at most $(24+3\cdot298)y/x<1/4$, contradicting hollowing.

The supports in $T$ thus span at least $h+1$ dimensions. For a generator $v$ of their common line, $w\bmod\langle v\rangle\mapsto v\wedge w$ is injective. Therefore $A$ contains an $h$-space in $v\wedge V^*$. There are fewer than $2^d$ choices of line, $[d-1:h]_2$ choices of this $h$-space and $[L-h:m-h]_2$ completions. The code charges zero for either Gaussian factor equal to one in the specified endpoint cases and uses the general upper bound otherwise.

## Hyperplanes

For $d=h+1$, the annihilator of an $h$-space is a line. Each rank-two support plane covers exactly three hyperplanes. All higher ranks cover none, since a maximal isotropic space for rank $2j$ has dimension $d-j$. Thus $|S|\ge(2^d-1)/3$. In an ordered independent $(d-1)$-tuple from $S$, each of the first $d-2$ choices has at least $2^{d-3}$ options and the last has at least $2^{d-4}$. Indeed at step $i+1$ at most $2^i$ candidates are excluded. The ambient tuple count is at most $2^{(d-1)(2d-2)}$. Multiplying by $[L-h:m-h]_2$ and dividing by the per-space tuple lower bound gives exponent $d^2+(m-h)(L-m)+2$.

When $m=h$ and $d\ge8$, for every $c\in A$ one has $|S\cap(S+c)|\ge2|S|-2^{d-1}>35$. The rank-four count above excludes rank four for $c$, and no higher rank can be a sum of two rank-two forms. Every nonzero form in $A$ therefore has rank two. Its planes meet pairwise. If two span a three-space $U$ and a third omits their common line, it meets them along distinct lines and lies in $U$. A plane outside $U$ meeting the first two would intersect $U$ in their common line and miss the third. Hence either all planes share a line or all lie in $U$. The latter would give $m\le\dim\bigwedge^2U=3$. In the former case $A$ fills the $(d-1)$-space through its common line. There are at most $2^d-1$ such spaces, giving the returned exponent $d$.

## Use in the two routines

For the ordinary lift bound, set $w=n-d-m$, $s=h+1$ and
$$
F=\sum_{k=1}^{s}\left[m-\max\{0,k-2,m+\tbinom{k-1}{2}-\tbinom{s}{2}\}\right].
$$
The flag strictly increases after the first core vector. At most $\binom s2-\binom{k-1}2$ wedges remain after the first $k-1$ core vectors, so $F$ bounds the number of selected weight-two source pairs. Each first-layer pair uses at most $w$ lift bits after its mod-two value, and every selected weight-two source pair uses at most $w$ bits in layers of weight at least three. Those layers have total logarithmic size at most $w$. Pairs of strictly increasing layer weights there account for at most $sw^2/2$ more commutator bits. The first power layer costs at most $d(n-d)$ and the other layers together at most $(n-d)^2/2$, by summing the later and same-layer terms of (47). These terms give exactly the ordinary C++ cost after multiplying by four. [Li and Qiao, Section 2.1](https://arxiv.org/html/2610.14509v3#S2.SS1) · [Proposition 2.4](https://arxiv.org/html/2610.14509v3#S2.Thmtheorem4) · [Equation (47)](https://arxiv.org/html/2610.14509v3#S3.E47)

For the specialized depth bound, after fixing the higher core maps let $v$ be the second layer's logarithmic size, $b_2$ its breadth and $D=\binom{d-s}2$. With the defining pair values fixed, the two upper bounds for first-layer brackets are $(L-m)v-Db_2$ and $N+(L-m)(v-m)$, where $N$ is the normalized map exponent just proved. Each unprescribed lifted pair has $2^{v-m}$ choices. Taking the minimum adds $\min(0,N-m(L-m)+Db_2)$ to the breadth-based count. Equation (54) gives the alternative leading counts, and (87) combines them with the uniform conditional counts for the remaining entries. At class two $b_2=0$. This proves the map adjustment in `first_with_map`. [Li and Qiao, Remark 4.4](https://arxiv.org/html/2610.14509v3#S4.Thmtheorem4) · [Theorem 6.3](https://arxiv.org/html/2610.14509v3#S6.Thmtheorem3)

The routines enumerate triples with $h<d$, $h\le m<\binom h2$ and $d+m\le140$ or $336$, respectively. The specialized routine covers 147,917 triples, including 2,987 with $1\le\binom h2-m\le3$. The ordinary routine covers 2,420,176 triples through 336. In the specialized range $h\le16$ when $1\le\binom h2-m\le3$, since $d+m\ge h+1+\binom h2-3$. All the incidence shifts fit signed 64-bit arithmetic. The specialized map exponent is at most 172,827. The ordinary map-and-lift quarter-bit costs are at most 847,870 and 11,440,362 at the endpoints 140 and 336, respectively. For each triple the variable terms in the ordinary cost increase with $n$ within each of the two branches at 140.
