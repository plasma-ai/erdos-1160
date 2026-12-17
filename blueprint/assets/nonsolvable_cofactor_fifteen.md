# The nonsolvable part of odd cofactor fifteen

Write $g(n)$ for the number of isomorphism classes of groups of order
$n$. For every integer $m\ge132$, the total number of nonsolvable
isomorphism classes of order below $2^m$ and odd part exactly 15 is
less than $g(2^m)/4$.

## Reduction to two quotients

Let $G$ be such a group, $P=O_2(G)$, $Q=G/P$ and $R$ the solvable
radical of $Q$. The nonsolvable group $Q/R$ has a nonabelian simple
composition factor. By the odd-order theorem and Burnside's theorem,
its order has at least two distinct odd prime divisors, so the odd
part of $|Q/R|$ is 15. Thus $R$ is a 2-group. Since $O_2(Q)=1$, we
have $R=1$. The socle of $Q$ has exactly one simple direct factor
$T$, with odd part 15. By the [simple-group order bound](simple_order_balance.md),
$|T|_2\le 15^{6/5}/2<16$, so $|T|\le120$. The finite simple group
order list gives $T=A_5$. A radical-free group embeds into the
automorphism group of its socle, so $A_5\le Q\le S_5$ under this
identification. Consequently $Q$ is $A_5$ or $S_5$. These quotients
cost respectively six and seven bits in the comparison exponent,
since their orders are 60 and 120.
[Breuer, nonabelian simple groups by order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html) · [ATLAS, A5 and S5](https://brauer.maths.qmul.ac.uk/Atlas/alt/A5/A5.html)

## Extension counts above a fixed 2-group

Let $|P|=2^n$, let $d$ be its Frattini rank, and put $w=n-d$.
Let $V=P/\Phi(P)$ and $v=v_5(|\operatorname{GL}(d,2)|)$. The number
of extensions of $P$ by $A_5$ and by $S_5$, counted up to isomorphism
and with no marking required, is at most
$$
8\cdot5^v 2^{dw+d(d-1)/2+n}
\quad\text{and}\quad
8\cdot5^v 2^{dw+d(d-1)/2+3n},
$$
respectively. These bounds also allow groups with any normal subgroup
of the indicated kernel type, which can only increase the count.

Use the ATLAS presentation for $A_5$ on $a,b$ of orders 2 and 3 with
$(ab)^5=1$. The elements $b$ and $ab$ have lifts $y,z$ of orders 3
and 5 by Schur–Zassenhaus in their separate preimages. Put $x=zy^{-1}$,
a lift of $a$. For $S_5$, use the presentation on $c,d_1$ of orders
2 and 4, with $(cd_1)^5=[c,d_1]^3=1$. Lift $cd_1$ to $z$ of order 5
and choose any lift $x$ of $c$. The lift of $d_1$ is $x^{-1}z$.
[ATLAS presentations](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A5/#presentations)

In either case the conjugation action of $z$ on $P$ has order dividing
5, so relabel $P$ by an automorphism to put it in a fixed Sylow
5-subgroup of $\operatorname{Aut}(P)$. That Sylow subgroup embeds into
$\operatorname{GL}(V)$ because the Frattini kernel is a 2-group.
This gives at most $5^v$ choices for the action of $z$.

On $V$ the action of $x$ is $I+N$, with $N^2=0$, since $x^2\in P$.
For $k=\operatorname{rank}N$, choose $\operatorname{im}N$ and then a
map $V/\operatorname{im}N\to\operatorname{im}N$. This gives at most
$4\cdot2^{2k(d-k)}$ choices. Lifts of the linear action to
$\operatorname{Aut}(P)$ are determined by images of $d$ generators,
so there are at most $2^{dw}$ lifts per linear action. The relator
value $x^2\in P$ is fixed by conjugation by $x$, so its image in $V$
lies in the fixed space of dimension $d-k$. It therefore gives at
most $2^{n-k}$ choices. For $A_5$, the other two relator values are
already fixed by the lifts of orders 3 and 5. For $S_5$, the fourth
power and commutator cube relators cost at most $2^n$ each.

The two conjugation actions and these relator values specify the
extension. Present it with a presentation of $P$, the two lift
generators, their stated conjugation actions and the lifted relators.
The image of $P$ is normal in the presented group and the quotient
is the given $A_5$ or $S_5$. Thus the presented group has order at most
$|P||Q|$ and surjects onto the group providing the data, which has this
order.

The maximum of $2k(d-k)-k$ is $d(d-1)/2$ at
$k=\lfloor d/2\rfloor$. Reducing $k$ by $t$ lowers the exponent by
$2t^2-t$ if $d$ is even and $2t^2+t$ if $d$ is odd. Summing over $k$
costs less than twice the maximum. This proves the displayed
weights. Also $v=b+v_5(b!)\le5d/16$ for $b=\lfloor d/4\rfloor$, by
lifting the exponent in $2^{4i}-1$ and noting that 5 divides
$2^j-1$ only if $4\mid j$. As $5^5<2^{12}$, $5^v\le 2^{3d/4}$.
In particular the combined fixed-kernel weight is at most
$$
2^{d^2/2+dw+d/4+3n+4}\le2^{n^2/2+13n/4+4}.
\tag{1}
$$

## Small kernels

For $n\le107$, the [elementary rank bound](odd_order_comparison.md#a-bound-by-frattini-rank-for-prime-powers)
gives $g(2^n)\le(n+1)2^{n^3/8}$. Multiply by (1) and sum over
$n\le107$. Since $115^2<2^{14}$, the result is below
$$
2^{107^3/8+107^2/2+13\cdot107/4+23}=2^{1273805/8}.
$$
Write $J(j)=2j^3/27-4j^2/9+2j/9-2$ for the Higman lower exponent. The gap $J(132)-1273805/8$ equals $82217/24$, so the small kernels contribute fewer than $g(2^m)/32$ for $m\ge132$. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

## Strictly nonsaturated low-rank kernels

Let $n\ge108$ and $x=d/n<91/200$. The strictly nonsaturated Sims
parameters have the normalized cubic contribution
$$
B(x,y,z,u)=\frac{1-x-u}{2}\bigl(x^2+u(1-x)\bigr)-\frac{uy(y-u)}2,
$$
where $u$ is the Sims rank minus one divided by $n$, $y$ is the
second-layer rank divided by $n$, and $z=1-x-y$. In particular
$0\le u\le\min(x,y)$. The upper bound $B\le1/16$ follows from the estimate
following (129).
[Li and Qiao, equation (128)](https://arxiv.org/html/2610.14509v3#S11.E128) · [Equation (129) and the bound for $x\le1/2$](https://arxiv.org/html/2610.14509v3#S11.E129)

For $x\le29/100$, drop the last term and maximize over $u\le x$.
The resulting quadratic in $u$ is increasing on $[0,x]$, since its
derivative at $u=x$ is $(1-4x+2x^2)/2>0$. This gives
$B\le x(1-2x)/2$. For $x\ge29/100$, completing the square in $u$
instead gives
$$
B\le \frac{x^2(1-x)}2+\frac{(1-2x)^2}{8(1-x)}.
$$
On the rank interval in question the first term increases and the
second decreases, so both have rational endpoint bounds.

For the costs beyond the cubic term use the [finite presentation estimate](../tail_nine_fifteen.md#a-finite-presentation-estimate-without-a-size-cutoff). If $M$ is the second-layer rank, the map error is at most $4\binom d2+4Md+16d+5M$. Since $M\le n-d$, this is at most $(4x-2x^2)n^2+(5+9x)n$. The lift and power-array quadratic errors are bounded by $9(1-x)^2/16$ and $(1-x^2)/2$, respectively. A fixed kernel extension contributes $x-x^2/2$ to the quadratic term for either quotient. The sum of these four quadratic terms is
$$
E(x)=17/16+31x/8-39x^2/16,
$$
which increases for $x\le91/200$. The recorded data and breadth
sequence use at most $(2n+2)\log_2n+4n-1$ bits. For $n\ge108$,
$\log_2n/n\le7/108$, using the numerator at most seven through 128
and the decreasing dyadic bounds $k/2^{k-1}$ for $k\ge8$.
Thus the data contribute at most $(979/5832)n^2$ bits.

For $A_5$ the remaining extension weight uses $(1+x/4)n+3$ bits
and the target is $J(n+6)-n$. For $S_5$ these are $(3+x/4)n+3$
and $J(n+7)-n$. The coefficient of $n$ in the difference between
the upper and target is the same in the two cases. The $S_5$ target
has the larger quadratic and constant terms, so the first case
suffices. Set $N=108$. For a rank cell $[l,r]$ let $B_*$ be the upper
bound for the cubic term just derived, capped at $1/16$. The logarithm
of the weighted count minus its target, divided by $n^2$, is at most
$$
N(B_*-2/27)+E(r)+\frac{979}{5832}-\frac89
+\frac{37/9+37r/4}{N}+\frac{11}{3N^2}.
$$
The negative cubic difference and the positive lower-order terms make
this comparison decrease with $n$. The [rational computation](nonsolvable_cofactor_fifteen.py)
checks strict negativity in every one of 455 cells of width $1/1000$.
Each cell bounds the fixed data using a common recording allowance,
so the number of cells does not multiply the count.

## Other low-rank kernels

For $n\ge108$ we also count the saturated and binary-endpoint groups
with $d\le n/2$, covering the nonabelian low-rank groups left by the
previous section. A sufficient upper logarithm on their unweighted total
is
$$
J(n+6)-n-\left(3n^2/8+13n/4+4\right)
=2n^3/27+37n^2/72-49n/36-14/3.
\tag{2}
$$
Indeed $d^2/2+d(n-d)\le3n^2/8$ when $d\le n/2$. For $108\le n\le264$,
the [finite computation](low_rank_saturated_finite.cpp)
verifies the exact fixed-data comparison with (2), using the
profiles and allowances of the [saturated low-rank proof](low_rank_saturated.md).
Compile the computation with a C++17 compiler and run it with
`--cofactor-fifteen` to select the target and rank range. As in that proof,
the elementary-rank family and the recorded-data family both use two
bits of spare room, which covers their addition. For $n\ge265$, the
same proof gives the stronger exponent $2n^3/27-4n^2/9-1$.

Abelian kernels are indexed by partitions of $n$, of which there are
at most $2^n$. Multiplying by (1) gives an exponent at most
$n^2/2+17n/4+4<J(n+6)-n$ for $n\ge108$. All groups counted satisfy
$n+6\le m$. The four low-rank pieces thus cost at most
$4\cdot2^{1-108}g(2^m)$.

## High-rank kernels

Let $n\ge108$ and $d\ge91n/200$. Then $d\ge50$ and $w\le109d/91$.
Use the [central Frattini extension comparison](frattini_extension_comparison.md)
with $b=6$ for $A_5$ and $b=7$ for $S_5$. Its dimension hypothesis
holds since $D=d(d+1)/2\ge2w+7$. At fixed $n,d,b$ each kernel
contributes at least weight $2^{b(D-2w-b)-d^2}$ to the count of
order $2^{n+b}$, and the sum of the weights is at most $g(2^{n+b})$.

Subtracting the separate extension exponents gives gains of at least
$$\begin{aligned}
A_5:\quad &\frac32 d^2-dw+\frac74d-13w-39
\ge\frac{55}{182}d^2-\frac{5031}{364}d-39,\\
S_5:\quad &2d^2-dw+\frac14d-17w-52
\ge\frac{73}{91}d^2-\frac{7321}{364}d-52.
\end{aligned}$$
Both exceed $d/2$ at $d=50$ and their quotients by $d$ increase
thereafter. For each $d$ there are at most $2d+1$ values of $w$.
Direct product cancellation gives $g(2^{n+b})\le g(2^m)$ whenever
the corresponding mixed order occurs. The high-rank pieces cost
at most $2g(2^m)\sum_{d\ge50}(2d+1)2^{-d/2}<g(2^m)/32$.
Adding the three kernel ranges proves the comparison.
