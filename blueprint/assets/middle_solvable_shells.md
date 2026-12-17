# A finite shell comparison for solvable groups of mixed order

Write $g(n)$ for the number of isomorphism classes of groups of order
$n$, and let $h$ be the odd part of an order $2^a h$. In each row, the
cumulative number of solvable groups with $a\ge1$, $2^a h\le2^m$, and
the stated restriction on $h$ is less than $g(2^m)/4$.

| Exponents $m$ | Odd parts $h$ |
| --- | --- |
| 26 through 331 | $h>2^{14}$ |
| 104 through 331 | $h>256$ |
| 110 through 331 | $h>128$ |
| 117 through 331 | $h>64$ |
| 123 through 331 | $h>32$ |
| 218 through 331 | $h>16$ |

The comparison includes groups with either Sylow position. The smaller
odd parts require their own bounds.

## An exact finite upper bound on $g(2^n)$

For a nonabelian $2$-group of order $2^n$, write $d,s$ for the Frattini
and Sims ranks, $u=\log_2|P'|$, $t=\log_2|\gamma_3(P)|$, $v=u-t$,
$\delta=n-d-u$, and $r=d(P'/\gamma_3(P))$. The Sims flag gives
$2\le s\le d$ and $s-1\le r\le\binom{s}{2}$. The second-layer defect
$e=v-r$ satisfies $0\le e\le\binom{\delta}{2}$ by Lemma 6.1.
The profile allowance includes four bits for the two multiplicative constants in the array count and multiplicity. At fixed $(n,d,u,t,s,r)$ the exponent before that allowance satisfies

$$
E \le (d^2u+du)/2-r^2-e+\binom{t}{2}+(d-1)\delta+X-D,
\qquad
D=\big((d-s-\delta)_+^2-(2d-s-sr)_+^2/4\big)_+.
$$

The derivation in [the joint presentation count](low_rank_saturated.md#fixed-data-estimates)
uses the exact power-word cost in (87) and drops the nonpositive
$\Delta_2$. Remark 6.4 permits the $s(\dim K)r$ independent affine
constraints in Proposition 13.2 after dropping that term, and
Proposition 13.1 gives the multiplicity for every nonabelian group.
Consequently the bound applies for every feasible $r$. [Li and Qiao, Section 6](https://arxiv.org/html/2610.14509v3#S6) · [Section 13](https://arxiv.org/html/2610.14509v3#S13)

The breadth term is $X=0$ at $t=0$. Otherwise
$\ell=su-\binom{d-s}{2}$, $C=(u^2-v^2-3t-2v+2)/2$, and

$$
X\le s\min(C,su(B-1))+\ell B,\qquad \lceil t/s\rceil\le B\le t.
$$

For integer $B$ the maximum is among the two endpoints and the two
integers around $1+C/(su)$, clipped to the interval. At fixed
$(n,d,u,t,s)$, the raw bound decreases with $r$.

For $n\le140$ an exact depth optimization also bounds $X$.
At a deeper stage let $x=s_i$ be the current log layer size
and $R$ the total size of the subsequent layers. The next size
$y$ satisfies $1\le y\le\min(R,sx)$ and its breadth parameter
$b_i$ lies in $[\lceil y/s\rceil,\min(x,y)]$. In (78) replace
$r_i$ by $x$ and bound the number of selected relations at
weight $i$ by $sx$. The transition cost for $X$ is at most
$$
sx(R-y)+b_i\big(s(x+y-b_i+1)-\tbinom{d-s}{2}\big).
$$
Add the optimal continuation at $(y,R-y)$, with value zero
when $R=0$. At the first transition ($i=2$) use $x=v$ for
the range of $y,b_i$, use $r$ in place of $x$ in the linear
breadth coefficient, and use
$\sum_{k=1}^s(r-\max(0,k-2,\binom{k-1}{2}-\binom{s}{2}+r))$
in place of $sx$ in the first term, by the selected-relation
count in Proposition 5.10. For each $(x,R,y)$ the two clipped
integers around the vertex of the breadth quadratic suffice.
The resulting maximum and the coarse breadth bound both apply
after making the independent leading-coordinate constraints,
so the computation uses the smaller one with the same multiplicity
saving. [Li and Qiao, equation (55)](https://arxiv.org/html/2610.14509v3#S5.E55) · [Lemma 6.2 and equations (78) and (82)](https://arxiv.org/html/2610.14509v3#S6.E78) · [Proposition 5.10](https://arxiv.org/html/2610.14509v3#S5.Thmtheorem10)
For interval pruning at fixed $(n,d,u,s)$, put $T=u-s+1$ and
$C_*=(u^2-(s-1)^2)/2$. If $\ell>0$ then $X\le sC_*+\ell T$.
For $\ell\le0$, maximize over $B-1\ge0$, use $C\le\min(C_*,uT)$,
and include the zero-depth value to get
$X\le\max(0,\ell+\min(C_*,uT)(s^2u+\ell)_+/(su))$.

When $r<\binom{s-1}{2}$, a second bound uses the dual image of the
leading alternating commutator map. Put $h_0=s-1$ and
$\nu=\binom{h_0}{2}-r$. The [fixed-width map argument](low_rank_strict_nonsaturation.md#a-fixed-width-map-bound)
gives $q=h_0-4,h_0-2,h_0-1$ independent forms of rank at most
$2(h_0-2)$ for $\nu=1,2,3$ respectively. For $\nu\ge4$ it gives
$q=h_0-1$ forms of rank at most $2A$, for the smallest $A\ge1$
with $(A+1)(2h_0-A-2)/2\ge r+4$. In the first three cases set
$A=h_0-2$. With $L=\binom d2$, each of the $q$ forms has at most
$2^{M}$ possibilities, where $M$ is $L$ if $A>d/2$ and
$\min(L,A(2d-2A-1)+5)$ otherwise. Completing the span to the $r$-space
costs at most $(r-q)(L-r)+2$ bits. The defining pairs identify the
leading map from its dual image at fixed data.

Put $w=n-d-r$. Weight-one lifts cost at most $Lw$ bits. The
[selected weight-two relations](cofactor_three_all_ordinary.md#smaller-map-counts-near-the-endpoint)
cost at most $w\sum_{k=1}^s(r-\max(0,k-2,\binom{k-1}{2}-\binom{s}{2}+r))$.
The remaining higher lifts cost at most $sw^2/2$, and the power array
costs at most $(n^2-d^2)/2$. For $n\le140$, also use the
unrestricted Gaussian upper $r(L-r)+2$ on the leading map
when it gives a smaller bound.

Both fixed-data bounds include the same
[profile-specific allowance](low_rank_saturated.md#finite-interval).
It covers first and second layer relative orders, the positive
increments of the Sims flag, the defining pairs in layers two and
higher, the deeper layer ranks, the breadth sequence, the five
profile coordinates, the two dimensions used by the multiplicity
count, and the four-bit constant. The computation takes the minimum of
the two fixed-data bounds when both apply. The maximum of these
estimates after including the allowance bounds the total across
profiles included in that allowance. Each rank can also be counted
using the elementary $nd(n-d)/2+\lceil\log_2(n+1)\rceil$ bound,
where the allowance already covers summing across all such ranks.
The abelian groups contribute at most $2^n$ and are counted
together with the elementary-rank terms, using one of the $n+1$
slots in the elementary allowance. One extra bit sums the
fixed-data subfamily and the elementary subfamily.

The [finite kernel computation](unweighted_finite_kernels.cpp) stores
exponents in quarter-bits and outputs a [table](unweighted_finite_kernels.tsv)
for $19\le n\le336$. For smaller $n$ the comparison uses the
elementary bound $n\,2^{n^3/8}$.

## Shell arithmetic

Set $B=\log_2 h$ and $b=\lceil B\rceil$. If $a\ge1$ and
$2^a h\le2^m$, then $a+b\le m$. The
[solvable group bound](solvable_large_odd_part.md)
gives a log count at each order of at most

$$
E_1(a,b)=\frac{a^3+b^3/\rho^2}{8}+\frac{a^2}{2}+ab+
\frac{b^2}{2\rho}+\frac{9(a+b)}2,\qquad \rho=84/53 .
$$

A count over a fixed Sylow subgroup gives a second bound. Put $\Gamma=G/O_2(G)$ and fix its Sylow
$2$-subgroup $T$ and an odd Hall subgroup $H$. Given the projection
from the fixed Sylow $S$ to $T$, the Hall action on the kernel
specifies the outer action on the kernel. Restriction of extension
classes to $T$ is injective by its odd index. If the kernel has
order $2^n$ and Frattini rank $d_0$, there are at most $h^{d_0}$
binary representations of $H$ up to linear isomorphism by
complete reducibility. Each type gives at most $2^{d_0^2}$
actual linear maps. The lifts of one linear map are conjugate
under the Frattini kernel of the automorphism group, by
Schur-Zassenhaus, so they number at most $2^{(n-d_0)d_0}$.
Thus for $|S|=2^a$ and
$|T|=2^j$, the number over $S$ and $\Gamma$ is at most
$2^{ja+(a-j+B)(a-j)}\le 2^{a^2+aB}$.
The [odd quotient estimate](solvable_moderate_odd_part.md#counting-groups-above-one-sylow-2-subgroup)
bounds the number of such $\Gamma$ for fixed $h$, summed over $j$,
by $2^{3B^3/5+4B^2+14B}$. In detail, the Fitting subgroup
of the solvable group $\Gamma$ has odd order because $O_2(\Gamma)=1$.
The quotient by it embeds in its outer automorphism group. The
odd Sylow rank bounds give $j\le8B/5$, by restricting to the Sylow
subgroups of the nilpotent Fitting subgroup. Substitute $j$ in
the fixed-order bound used for $E_1$, and allow $2^{2B}$ choices
of $j$. With $U(a)$ the finite upper exponent on
$g(2^a)$, this yields

$$
E_2(a,b)=U(a)+a^2+ab+3b^3/5+4b^2+14b.
$$

For one shell $(a,b)$ there are at most $2^b$ odd parts. There are fewer than $m^2$ shells. Write $J(m)=2m^3/27-4m^2/9+2m/9-2$, the explicit Higman lower exponent. For the included cells the computation checks that $\min(E_1,E_2)+b+2\,\operatorname{bitlength}(m)+2<J(m)$. This proves the listed bounds except for $26\le m\le34$, where this arithmetic covers $a\ge3$ for $h>2^{14}$ with the stronger margin $2\,\operatorname{bitlength}(m)+3$. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

## Small even exponents for $26\le m\le34$

For $a=2$ fix $e=v_3(h)$. Use upper bounds $U,V$ on $e\log_2 3$
and $\log_2(h/3^e)$. The exponent of the solvable fixed-rank
potential followed by summation over rank profiles is at most

$$
\frac{a^3+e^3\ell_3^++V^3/M^2}{8}
+\frac{a^2+e^2\ell_3^+}{2}+a(U+V)+eV+\frac{V^2}{2M}
+\frac72(a+U+V)
+\operatorname{bitlength}(a)+\operatorname{bitlength}(\max(1,e))+V/M,
$$

where $M=58/25<\log_2 5$ and $\ell_3^+$ is the upper estimate
on $\log_2 3$. The term $V^3/M^2$ bounds the prime-power cubic
cost summed over $p\ge5$. The last three terms bound the number of
Sylow rank profiles using $\prod_{p\ge5}v_p(h)\le2^{V/M}$
where the product is over primes dividing $h$.
The computation takes $\ell_3^-$ from the bit length of $3^{1024}$,
sets $U=e\ell_3^+$ and $V=m-a-e\ell_3^-$, and sets $V=0$ if
$V<M$, when $h$ has no prime divisor above $3$. For fixed $e$
there are at most $2^V$ eligible $h$. The computation adds $V$ to the
exponent, takes the maximum over $e$, and allows enough bits to
sum all values of $e$. The result is below $J(m)-4$.

For $a=1$ every group has a normal odd complement $H$, because its
Sylow subgroup of order two lies in the center of its normalizer.
For fixed $H$ the number of extensions is at most the order of a
Sylow $2$-subgroup $A$ of $\operatorname{Aut}(H)$, by
Schur-Zassenhaus and conjugacy of Sylow subgroups. For each prime
$p$ of $H$, the set of Sylow $p$-subgroups has odd size, so $A$ fixes
one such subgroup. The selected Sylow subgroups generate $H$, so
restriction embeds $A$ in the product of their automorphism
groups. The valuation estimate in the odd quotient argument gives
$|A|\le |H|^{8/5}$.
[Burnside's normal complement theorem, Cohn, Theorem 4.2](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/cohnalg3.pdf)

The [cumulative odd-order count](odd_order_comparison.md)
gives at most $2^{J(k)+10}$ groups of odd order up to $2^k$
for $25\le k\le33$. At $k\ge27$ its proof gives the stronger
$2^{J(k)}$ upper bound. At $k=25,26$ its exact lower benchmark
with $d=\lfloor(2k+1)/3\rfloor$, $w=k-d$ is at most
$2^{\binom{d+1}2w-d^2-w^2+4}$, since each general linear factor
has Gaussian product greater than $1/4$. The computation checks that
this last exponent is at most $J(k)+9$. The remaining odd terms
are bounded directly by $2^{J(k)}$ in the cited proof. With
$k=m-1$, the resulting $a=1$ contribution has upper exponent
$J(k)+10+8k/5<J(m)-4$.

Thus the contributions at $a=1$, $a=2$, and $a\ge3$ in this
early range sum to less than $g(2^m)/4$.

Run the computations from the directory containing this note.

These commands use [`middle_solvable_shells.py`](middle_solvable_shells.py).

~~~sh
clang++ -std=c++17 -O3 unweighted_finite_kernels.cpp -o ./erdos1160-kernel-bounds
./erdos1160-kernel-bounds 19 336 | diff -u unweighted_finite_kernels.tsv -
python3 -B middle_solvable_shells.py
~~~
