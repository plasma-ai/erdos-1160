# Nonsolvable groups of odd part twenty-one

Write $g(k)$ for the number of isomorphism classes of groups of order
$k$. For every $86\le m\le331$, the total number of nonsolvable groups
of order below $2^m$ and odd part 21 is less than $g(2^m)/256$.

## The radical-free quotient

Let $G$ be nonsolvable of odd part 21, $P=O_2(G)$ and $Q=G/P$.
Write $R$ for the solvable radical of $Q$. A nonabelian simple
composition factor of $Q/R$ has even order and has at least two
distinct odd prime divisors by the odd-order theorem and Burnside's
$p^a q^b$ theorem. Hence its odd part is 21 and $R$ is a $2$-group.
Since $O_2(Q)=1$, we have $R=1$. The socle of $Q$ has exactly one
simple factor $T$, again of odd part 21. The
[simple-group order bound](simple_order_balance.md) gives
$2|T|_2\le21^{6/5}<64$, so $|T|\le336$. The census in this range
gives $T=\operatorname{PSL}_2(7)$, of order 168. Because $Q$ is
radical-free it embeds into the automorphism group of its socle.
Thus $Q$ is $\operatorname{PSL}_2(7)$ or $\operatorname{PGL}_2(7)$,
of order 168 and 336 respectively. Write $b=8$ or 9 for the ceiling
of the base-two logarithm of the quotient order. If $|P|=2^n$ and
$|G|<2^m$, then $n+b\le m$.
[Simple groups by order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html) · [ATLAS, $L_2(7)$](https://brauer.maths.qmul.ac.uk/Atlas/lin/L27/L27.html)

## Extensions above a fixed kernel

Fix $P$ of order $2^n$, write $d=d(P)$ for its Frattini rank, put
$w=n-d$, and let $V=P/\Phi(P)$. For $Q=\operatorname{PSL}_2(7)$
use the ATLAS presentation on $a,b_1$ with
$$
a^2=b_1^3=(ab_1)^7=[a,b_1]^4=1.
$$
Choose $y$ over $b_1$ and $z$ over $ab_1$ of orders 3 and 7
by Schur–Zassenhaus in their respective preimages, and put
$x=zy^{-1}$ over $a$. For $Q=\operatorname{PGL}_2(7)$ use the
presentation on $c,d_1$ with
$$
c^2=d_1^3=(cd_1)^8=[c,d_1]^4=1.
$$
Choose $y$ over $d_1$ of order 3 and any $x$ over $c$.
[ATLAS presentations](https://brauer.maths.qmul.ac.uk/Atlas/lin/L27/L27.html#pres)

In the first case, relabel $P$ by an automorphism to place the
action of $z$ in a fixed Sylow 7-subgroup of $\operatorname{Aut}(P)$.
In the second case, do this for the action of $y$ and a Sylow
3-subgroup. The kernel of the map to $\operatorname{GL}(V)$ is a
$2$-group, so the fixed Sylow subgroup has size at most
$p^{v_p(|\operatorname{GL}(d,2)|)}$, with $p=7$ or $p=3$ respectively.

The action of $x$ on $V$ is $I+N$ with $N^2=0$, since $x^2\in P$.
For $k=\operatorname{rank}N$, choose $\operatorname{im}N$ and the map
$V/\operatorname{im}N\to\operatorname{im}N$. The Gaussian binomial
bound gives at most $4\cdot2^{2k(d-k)}$ choices, and lifting the
action to $P$ costs at most $2^{dw}$ choices by recording images
of $d$ generators. The element $x^2\in P$ is fixed by $x$. Its
image in $V$ lies in a subspace of dimension $d-k$, giving at most
$2^{n-k}$ choices for $x^2$. In the first case the order choices
fix $y^3$ and $(xy)^7$, leaving $[x,y]^4$ with at most $2^n$
possibilities. In the second case they fix $y^3$, leaving
$(xy)^8$ and $[x,y]^4$ with at most $2^n$ possibilities each.

The two recorded actions determine the actions of $x,y$ on $P$.
They and the relator values determine the extension. Present a
group using a presentation of $P$, the two lift generators and
their conjugation and relator values. The image of $P$ is normal,
the quotient is $Q$, and the presented group surjects onto the
extension providing the data. Both have order $|P||Q|$ because the
presentation gives order at most $|P||Q|$. This is the same data
count as in the [odd-part 15 estimate](nonsolvable_cofactor_fifteen.md).

The maximum of $2k(d-k)-k$ is $d(d-1)/2$ for
$k=\lfloor d/2\rfloor$. Reducing $k$ by $t$ lowers the exponent
by $2t^2-t$ for even $d$, and by $2t^2+t$ for odd $d$.
The sum over $k$ thus costs less than one additional bit. Since
7 divides $2^j-1$ precisely when $3\mid j$, lifting the exponent
gives $v_7(|\operatorname{GL}(d,2)|)=r+v_7(r!)\le7d/18$ with
$r=\lfloor d/3\rfloor$. Likewise the 3-adic valuation is at most
$3d/4$. Using $7<2^3$ and $3^5<2^8$, the two extension bounds in
base-two logarithms are
$$
E_8(d,n)=d^2/2+dw+2d/3+2n+3,
\qquad
E_9(d,n)=d^2/2+dw+7d/10+3n+3.
$$
In particular they are at most $n^2/2+c_b n+3$, where
$c_8=8/3$ and $c_9=37/10$.

## Finite comparison

Let $U(n)$ be the smaller of the finite upper exponent from the [kernel table](unweighted_finite_kernels.tsv) and $n^3/8+\lceil\log_2(n+1)\rceil$. For $1\le n<19$ use the latter alone. The finite table is proved in the [finite shell comparison](middle_solvable_shells.md#an-exact-finite-upper-bound-on-g2n), and the other bound follows by summing the [elementary fixed-rank bound](odd_order_comparison.md#a-bound-by-frattini-rank-for-prime-powers) over the $n$ nonzero ranks. For each $b$ and $1\le n\le m-b$ the term to sum is at most $2^{U(n)+n^2/2+c_b n+3}$. The two trivial kernels contribute one group each. The [rational computation](nonsolvable_cofactor_twenty_one.py) takes the largest exponent and multiplies the count by a power of two that exceeds the number of summands. Against the Higman lower exponent $J(m)=2m^3/27-4m^2/9+2m/9-2$, the smallest gap is $144997/27$, attained at $m=86$. Thus the stated fraction holds throughout the finite interval. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)
