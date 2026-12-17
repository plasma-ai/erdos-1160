# Strictly nonsaturated cofactor-three kernels at every Frattini rank

For orders below $2^m$ of odd part three, the total count with a strictly nonsaturated 2-kernel of order $2^n$, $n\ge265$, is below $g(2^m)/8$. This holds for every Frattini rank and every nilpotency class. The [low-rank proof](low_rank_strict_nonsaturation.md) bounds the $S_3$-weighted count at $m=n+3$ for $d/n\le5/8$. The [rational interval computation](cofactor_three_all_ordinary.py) extends that bound to the remaining ranks on seven intervals, using 5,677 profile visits. Run `python3 -B assets/pointwise_cutoff_331.py | diff -u pointwise_cutoff_331.log -` from `blueprint/` to check both counts. The normal Sylow comparison at $m=n+2$ follows from the weight comparison and the separate low-rank bound below. The notation and common data and weight costs are from the low-rank proof. [Recorded output](../pointwise_cutoff_331.log)

## Smaller map counts near the endpoint

Keep $h=s-1$, $M=r_2$, and $\ell=\binom h2-M>0$. For $1\le\ell\le3$ the low-rank span in the dual hollowing space has dimension at least $q$, with $q=h-4,h-2,h-1$, respectively, using rank cap $2a=2(h-2)$. Split into dimensions $K\ge q+1$ and $K=q$. In the first case choose $q+1$ independent forms of rank at most $2a$, then a complementary subspace as before.

When $K=q$, let $r$ be the dimension of the span of the rank-two forms in the dual space. The union of isotropic loci covers the Grassmannian. The contribution from nonzero forms in the rank-two span is bounded by $(2^r-1)3\cdot2^{-h}$. Any form in the low span but outside the rank-two span has rank at least four, so the contribution of those forms is bounded by $(2^q-2^r)3\cdot2^{-(2h-3)}$. Any form outside the low span has saturated rank and contributes at most $(429/250)2^{-\binom h2}$, because the two constants in Lemma 8.2 are below $1.716$ and $1.533$. There are $2^M-2^q$ forms outside the low span, so their total contribution is at most $(2^M-2^q)(429/250)2^{-\binom h2}$. Thus $r$ must be at least the smallest integer for which the sum of the three contributions is at least one. If there is no such integer, this case is empty. Otherwise take $r$ independent rank-two forms, followed by $q-r$ independent forms of rank at most $2a$. Count completions by the same Gaussian upper bound. Add one bit to sum the two cases. For $\ell\ge4$ use the previous single-case map bound. [Saturated incidence bound, Li and Qiao, Lemma 8.2](https://arxiv.org/html/2610.14509v3#S8.Thmtheorem2) · [Low-span bound](low_rank_strict_nonsaturation.md#a-fixed-width-map-bound)

The selected weight-two relations can be counted using the final dimension of the Sims flag. Its increments satisfy $d_j-d_{j-1}\le j-1$, and the final value is $M$. Hence

$$d_{k-1}\ge\max\{0,k-2,\binom{k-1}2-\binom s2+M\}.$$

Compared with the previous use of $d_{k-1}\ge k-2$ for $k\ge2$, this saves at least

$$F=\sum_{k=1}^s\max\{0,k-2,\binom{k-1}2-\binom s2+M\}-\binom h2$$

relations. In the fixed-width commutator bound, reduce the coefficient of $w=n-d-M$ by $F$. This uses the sharper selected count first, and then bounds the number of bits per surviving relation by $w$. For example at $h=9,M=35$ it saves 34 relations, and the two low-span cases require either six forms at the higher cap or five rank-two forms. [Li and Qiao, Section 2.1](https://arxiv.org/html/2610.14509v3#S2.SS1) · [Proposition 2.4](https://arxiv.org/html/2610.14509v3#S2.Thmtheorem4)

In the polynomials of the low-rank proof, the changes are to replace $q$ by the actual number of selected low forms, replace the sum of their half ranks $qa$ by $r+(q-r)a$, replace $q a(2a+1)$ by $3r+(q-r)a(2a+1)$, and subtract $F(1-x)$ from $C(x)$ and add $FM$ to $D$. The one-bit union charge is also added to $D$ when there are two strata. This gives the high-rank map bound checked by the computation.

## Finer breadth cases

Write $u=\log_2|P'|$, $t=\log_2|\gamma_3(P)|$, $\delta=n-d-u$, and $e=u-t-M$. The exact joint upper bound from the low-rank proof remains valid. Let $[L,U]$ be a rank interval in $[5/8,1]$ and $A_*=\min_{x\in[L,U]}A(x)$, with $A(x)=2/27-x^2(1-x)/2$. The minimum occurs at the interval point closest to $2/3$. The normalized first-layer defect is at least $\delta\pi$, where $\pi=L^2/2-U/N>0$.

The same breadth coefficient bound has the following dependence on $n$. In the case $Z\le0$ from the low-rank proof, the normalized contribution of the breadth to the depth cost at $z=t/n$ is at most $\Lambda(n)z$, where

$$\Lambda(n)=(s+1)(1-L)-\frac{nL^2}{2s}+\frac{(2s+1)L}{2s}-\frac{s+1}{2n}.$$

This follows from the upper coefficient $(s^2+s)(1-L)/n-(L-s/n)(L-(s+1)/n)/2$ and $b\ge t/s$. In particular $\Lambda(n)\le\Lambda(N)=NZ/s$ for $n\ge N$, since the upper coefficient is nonincreasing and nonpositive. If $\delta\ge3$, use the penalty $3\pi$ and check the depth endpoints $z=0,1-L$.

For $\delta=0,1,2$, Lemma 6.1 gives $e\le\binom\delta2$. Thus the depth lies in

$$z\in[z_0,z_1]=[\max(0,1-U-(M+\delta+\binom\delta2)/N),1-L].$$

If $z_0>0$, then $b_2\ge1$, so the retained $-s^2u b_2$ term saves at least $C_*/n$, with $C_*=s^2\max(0,1-U-\delta/N)$. At each endpoint $z$ the comparison is controlled by

$$n A_* -\Lambda(n)z+C_*/n.$$

Its variable part is $n(A_*+zL^2/(2s))+((s+1)z/2+C_*)/n$. This is nondecreasing for $n\ge N$ if $N^2(A_*+zL^2/(2s))\ge (s+1)z/2+C_*$. The computation keeps the saving $C_*/N$ when that holds. Otherwise it uses just $\Lambda(N)z$ and drops the extra saving. Convexity in $z$ at each fixed $n$ makes the two endpoint comparisons sufficient.

There is a second bound when $\delta=0$, so $e=0$, $u=n-d$, and $t=u-M$. Put $\ell_0=su-\binom{d-s}{2}$. When $\ell_0\le0$, the first bound in (82) instead gives

$$X\le s(u^2-M^2)/2+\ell_0 t/s.$$

Here $s_2=M$ and $b\ge t/s$. Let $y=1-x$. After adding the $-M^2+\binom t2$ term of the joint bound, the normalized depth contribution is at most $P(x)-nA_1(x)-B_1(x)/n-C_1/n^2$, where

$$\begin{aligned}
P(x)&=(s+3)y^2/2+M x^2/(2s)+(2s+1)xy/(2s),\\
A_1(x)&=x^2y/(2s),\\
B_1(x)&=2yM+(2s+1)xM/(2s)+(s+1)y/2,\\
C_1&=(s+1)M(M-1)/2.
\end{aligned}$$

This follows by expanding the bound on $X$ and using $\binom t2\le t^2/2$. Bound $P(x)$ term by term above at the appropriate endpoint, $A_1$ below by the smaller of its endpoint values, and $B_1$ below at $U$. Then $n(A_*+\min A_1)+(\min B_1)/n+C_1/n^2$ is nondecreasing for $n\ge N$ if $N^3(A_*+\min A_1)\ge N\min B_1+2C_1$. If this fails, dropping both positive inverse terms remains a lower bound. [Li and Qiao, equation (55)](https://arxiv.org/html/2610.14509v3#S5.E55) · [Lemma 6.2 and equations (78) and (82)](https://arxiv.org/html/2610.14509v3#S6.E78)

## Interval checks and summation

The remaining normalized quadratic expense in the joint bound after the $S_3$ rank factor and data cost is at most $3x/2-x^2+\mu$. Its maximum on a cell is attained at the point closest to $3/4$. All other extrema are handled as in the low-rank proof. For $h\ge19$, use the original coarse map bound with the deficit $nA_*+h(L-1/2)$ for every high-rank cell. For $h<19$, each fixed $(h,M)$ passes through either the sharper map bound or the breadth tests.

For $x>1/2$, replacing the $S_3$ weight by the normal Sylow weight of at most $2^{n+1}$ saves at least $3n^2/8-n+12$ bits. This exceeds $J(n+3)-J(n+2)+1=2n^2/9+2n/9+11/27$ for $n\ge265$. For $x\le1/2$, the [low-rank normal Sylow bound](../normal_sylow_tail.md) saves more than $n^2/3$ bits below $J(n+2)-n$. Thus the two normal rank ranges each contribute at most $2^{-n-1}g(2^{n+2})$. Their sum is at most $2^{-n}g(2^{n+2})$, and the neither-normal ranks contribute at most $2^{-n}g(2^{n+3})$ per $n$. Summing these geometric bounds establishes the all-rank result.
