# Counting the binary kernels in the finite comparison

Let $g(2^n)$ count isomorphism classes of groups of order $2^n$. The finite comparison for Erdős 1160 uses upper bounds $g(2^n)^4\le 2^{U_n}$. The calculation below bounds the number of groups of each order. It uses the presentation theorems of Li and Qiao, v3. It counts the choices for the lower central layers with integers. [Primary source, Sections 2, 3, 4, 5, 6, 8 and 13](https://arxiv.org/html/2610.14509v3) · [Calculation](layer_count.py)

## Recorded generators and powers

Use a Sims core with $s$ generators. Write $d$ for the rank of the group, $u$ for the base-two logarithm of the order of its derived subgroup, $v$ for that of its second lower central layer, $r$ for the rank of that layer, $t=u-v$, and $\delta=n-d-u$. For a nonabelian group, $2\le s\le d$, $s-1\le r\le\binom{s}{2}$, and $0\le v-r\le\binom{\delta}{2}$. [Li and Qiao, Section 2.1](https://arxiv.org/html/2610.14509v3#S2.SS1) · [Lemma 2.3](https://arxiv.org/html/2610.14509v3#S2.Thmtheorem3) · [Lemma 6.1](https://arxiv.org/html/2610.14509v3#S6.Thmtheorem1)

Write $G(a,b)$ for the binary Gaussian binomial coefficient. For a layer of size $2^x$ with $k$ generators, take the sum of the power-word bounds in [equation (47)](https://arxiv.org/html/2610.14509v3#S3.E47) over the positive relative-order exponents $a_1+\cdots+a_k=x$. The same-layer factor is
$$
 \sum_{a_1+\cdots+a_k=x} 2^{\sum_j(k-j)(a_j-1)}=G(x-1,k-1).
$$
This is the coefficient of $T^{x-k}$ in $\prod_{j=0}^{k-1}(1-2^jT)^{-1}$, by the Gaussian recurrence. When the layer exponent divides $2^e$, restrict the sum to $a_j\le e$. The factor for power words falling in later layers is $2^{kR}$, where their total logarithmic size is $R$.

Every layer of weight at least two has exponent dividing $2^{1+\lfloor\delta/2\rfloor}$. Indeed the abelianization has $d$ cyclic factors with a total of $\delta$ exponent units above one. All but possibly the largest factor have exponent at most this bound. A bracket of two generators of the largest cyclic factor vanishes by alternation. All other brackets are killed by the bound. Iterated brackets generate the later layers and preserve that annihilator. More generally, if a layer has logarithmic size $x$ and rank $k$, its exponent divides $2^{x-k+1}$. This bound also passes to subsequent layers.

In the flag of equation (23), choose the independent defining commutators in each nonempty block and order the chosen indices increasingly. The choices of the flag increments and their defining pairs together are bounded by the coefficient of $T^r$ in
$$
 \prod_{j=1}^{s-1}((1+T)^j-1).
$$
The same ordering convention applies independently to the chosen defining pairs in each higher layer. A minimum generating subset can always be sorted and its relative orders then recorded in that order. The variation of the outside generators in Proposition 13.1 fixes these pairs.

## Summing the higher layers

At a layer of logarithmic size $x$ and rank $k$, let $R$ be the remaining logarithmic size, $y$ the size of the next layer and $l$ its rank. Put $D=\binom{d-s}{2}$. Its breadth $b$ satisfies $\lceil y/s\rceil\le b\le\min(x,y)$ by equations (48) through (51).

The number $F$ of selected source pairs is $sk$ above the second layer. At the second layer use the upper bound
$$
 F=sr-\sum_{j=1}^s\max\{0,j-2,r+\tbinom{j-1}{2}-\tbinom{s}{2}\}.
$$
The selected index range gives $\sum_j(r-d_{j-1})$ pairs. The flag increases strictly, and at most $\binom{s}{2}-\binom{j-1}{2}$ further pairs are available after its prefix. Thus the displayed expression is an upper bound even when flag data vary. [Li and Qiao, Proposition 2.4](https://arxiv.org/html/2610.14509v3#S2.Thmtheorem4) · [Section 2.3](https://arxiv.org/html/2610.14509v3#S2.SS3)

There are at most $\binom F l$ choices of the sorted defining pairs. Each of its $l$ commutators is its designated generator and has fixed higher coordinates. Conditional on the graded bracket, the undetermined positive-excess entries at this source therefore cost at most $(F-l)(R-y)$ bits. The outside-pair saving for this positive excess comes from distinct first-layer positions. Including the next layer's power words adds $l(R-y)$ bits. [Li and Qiao, proof of Proposition 5.10](https://arxiv.org/html/2610.14509v3#S5.Thmtheorem10)

For the leading values against the core use the smaller of $sb(k+y-b+1)$ ([Proposition 4.2](https://arxiv.org/html/2610.14509v3#S4.Thmtheorem2)) and $(sk-l)y$ (all core coordinates with the defining values fixed). The breadth saving in (78) is $Db$. The integer recurrence sums these bounds over $b,y,l$ and multiplies by the power-word factor and the continuation. It carries a common factor $2^{DR}$ to represent negative exponents exactly. The initial power and commutator factor is
$$
 2^{(\binom{d+1}{2}-r)u+rt}.
$$
Here $du+rt$ counts the power words entering subsequent layers from the first two, and $(\binom d2-r)u$ is the initial term in (87).

## Bounding the leading commutator maps

The dual image of the leading bracket is an $r$-space in the space of alternating forms on a binary $d$-space. Once the $r$ defining positions are fixed, the dual image determines the map because evaluation at those positions gives the identity matrix in the recorded basis. Set $h=s-1$. Every $h$-space is totally isotropic for some nonzero form in the dual image, by minimality of the core dimension (equation (20)).

Let $I_j$ count the isotropic $h$-spaces for one form of rank $2j$ and let $A_j$ count all forms of that rank. The script evaluates the finite field formulas of Sections 4 and 8. Equivalently, to obtain $I_j$, choose the intersection of the $h$-space with the radical, choose its isotropic projection in a symplectic complement, then choose a lift modulo the intersection. To obtain $A_j$, choose the radical and a nondegenerate alternating form on the quotient.

For each threshold $j$, write $L$ for the number of ambient nonzero forms of rank at most $2j$, $I$ for the largest incidence among them, and $J$ for the largest incidence at higher ranks. Any qualifying dual image must have at least $c$ low-rank forms, where
$$
 c(I-J)\ge G(d,h)-(2^r-1)J
$$
means that $c$ may be taken as the ceiling of the right side divided by $I-J$ when both are positive. For each $k$ with $c>2^{k-1}-1$, a qualifying image supplies at least $\prod_{i=0}^{k-1}(c-2^i+1)$ ordered independent tuples of these forms. Across the ambient space there are at most $L(L-1)\cdots(L-k+1)$ such tuples, each lying in $G(\binom d2-k,r-k)$ candidate images. Dividing bounds the number $M$ of normalized maps. Take the minimum over these bounds and the unrestricted $2^{r(\binom d2-r)}$.

With first breadth $b$, apply the improvement in (86) by multiplying the array bound by the smaller of one and $M2^{Db-r(\binom d2-r)}$. Apply it only once, at the first transition. At class two take $b=0$.

## From presentations to groups

For $z=\dim Z_0$ and $k=\dim K$ in Section 13, at least $|\mathrm{GL}(z,2)|/2^{zk}$ distinct arrays describe each group in the $(z,k)$ stratum. There are exactly $2^{sk}G(d-s,k)$ coordinate $k$-spaces disjoint from the fixed core. Each imposes $skr$ independent scalar conditions by Remark 6.4. Sum the array bounds over these coordinate spaces and divide by the multiplicity within each $(z,k)$ stratum. Summing the resulting bounds over $z$ and $k$ gives a second upper bound on the number of groups. Take the smaller of the separate bounds on maps and multiplicities. [Multiplicity division](binary_kernel_presentation.md#division-by-the-number-of-presentations)

A further choice combines the bounds. Vary only $z=\max(0,d-s-\delta)$ outside elementary basis vectors, fixing the other ones. This many are available by (148). If the intersection of this subspace with $K$ has dimension $q$, put its basis in the last $q$ positions. The number of bases so chosen is $|\mathrm{GL}(q,2)||\mathrm{GL}(z-q,2)|2^{q(z-q)}$. If two bases give the same arrays, each coordinate agrees modulo this intersection by the proof of Proposition 13.1. Hence at least $|\mathrm{GL}(z-q,2)|$ distinct arrays occur per group. At their last $q$ positions the core brackets vanish modulo two, saving $srq$ bits by Remark 6.4. Take the smaller of this bound and the map bound, divide by the multiplicity, and sum over $q$. This use of adapted bases follows the existing argument for high ranks. [Adapted basis argument](assets/strict_high_smaller.md)

At each rank $d$, the elementary bound $2^{nd(n-d)/2}$ is also available. The script sums the smaller rank bounds and adds at most $2^{n-1}$ abelian types. It can replace an individual small contribution with the larger coarse bound from Lemma 6.2 and the finite metadata count in the earlier argument. The threshold for doing that affects speed and precision only. Each output row gives $n$, an upward-rounded upper bound on $4\log_2 g(2^n)$, the input $U_n$, and the difference. A nonnegative difference verifies the required inequality for that row. [Elementary rank count](assets/odd_order_comparison.md) · [Coarse breadth and metadata count](assets/low_rank_saturated.md)
