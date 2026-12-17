# The odd-order contribution in Erdős Problem 1160

Write $g(n)$ for the number of isomorphism classes of finite groups of
order $n$. For every integer $m\ge 21$,
$$
\sum_{\substack{1\le n\le 2^m\\n\text{ odd}}}g(n)<g(2^m).
$$
Together with the known finite comparisons this settles the odd-order
part of Erdős Problem 1160. The proof uses the odd-order theorem and
gives explicit comparisons for the entire remaining range.
[Erdős Problem 1160](https://www.erdosproblems.com/1160)

## Counting elementary abelian extensions

Let $S(n)$ count the solvable groups of order $n$. Every nontrivial
solvable group has a minimal normal subgroup that is elementary abelian.
Fix its possible order $p^r$, and fix a quotient group $H$ of order
$n/p^r$. Put $a=v_p(|H|)$ and $z=\sum_{q\ne p}v_q(|H|)$.

Choose one Sylow subgroup of $H$ at each prime. Their union generates
$H$, because the order of the subgroup generated is divisible by all
the Sylow orders. Their generating tuples have length at most the
corresponding prime exponents. An action of $H$ on the kernel $V=C_p^r$
may be conjugated to send the chosen Sylow $p$-subgroup into a fixed Sylow
$p$-subgroup of $\operatorname{GL}(r,p)$. The action representatives
are thus counted by at most
$$
p^{a\binom r2+r^2z},
$$
using the order of the Sylow $p$-subgroup for those generator images
and the whole linear group for the remaining generators.

For each action, restriction in cohomology to a Sylow $p$-subgroup is
injective, since corestriction after restriction multiplies by
the index, which is prime to $p$. A group of order $p^a$ has a
polycyclic presentation with $a$ generators, $a$ power relators and
$\binom a2$ conjugation relators. For fixed action and lifts of these
generators, the relator values in $V$ determine the extension with the
specified kernel and quotient. Indeed the corresponding lifted
presentation has a normal image of $V$ and the specified Sylow group
as its quotient. Its order is at most the product of their orders, and
it surjects onto any realization, whose order equals that product.
This bounds the number of cohomology classes by
$p^{r\binom{a+1}2}$. Multiplying, the extension exponent is
$$
E_p(r,a,z)=\frac12 ar(a+r)+r^2z.
$$
Sum over the choices of $p^r$ and quotient to give a recurrence upper
bound on $S(n)$.

## An envelope with separate weights for 3 and the other odd primes

Set $L=84/53<\log_2 3$ and $M=58/25<\log_2 5$. Let
$U=v_3(n)\log_2 3$ and $V=\log_2(n/3^{v_3(n)})$. The envelope is
$$
G(U,V)=\frac{U^3}{6L^2}+\frac{V^3+9UV^2}{6M^2}+\frac32(U+V).
$$
We show $S(n)\le 2^{G(U,V)}$ by induction on odd $n$, starting from $1$.
Use the letters $U,V$ for the mass before an extension step and put
$x=r\log_2 p$.

For $p=3$ the exponent cost in bits is at most
$$
\frac{xU(x+U)}{2L^2}+\frac{x^2V}{LM}.
$$
Here the other prime exponents sum to at most $V/M$. The potential
increment before its linear term exceeds this cost by at least
$$
\frac{x}{6}\left(\frac{x}{L}-\frac{3V}{M}\right)^2.
$$
For $p\ge 5$, write $V=y+z_0$, where $y=a\log_2p$ and $z_0$ is the
mass on the other non-3 primes. The cost within the non-3 primes is at
most $xy(x+y)/(2M^2)+x^2z_0/M^2$. The increment of $V^3/(6M^2)$
exceeds that by
$$
\frac{x^3/6+xz_0(2y+z_0-x)/2}{M^2}\ge\frac{x^3}{24M^2}.
$$
The inequality uses $z_0(z_0-x)\ge-x^2/4$. The cost associated with 3
is at most $x^2U/(LM)$ and is covered by the increment of $3UV^2/(2M^2)$,
since $3L\ge2M$. Thus in both cases each summand in the induction has
a factor of at most $p^{-3r/2}$ after the linear increment. The factors
for all choices sum to less than one, because
$$
\sum_{p\text{ odd},\,r\ge1}p^{-3r/2}
\le \frac{3^{-3/2}+\int_1^\infty(2t+1)^{-3/2}\,dt}{1-3^{-3/2}}
=\frac{4}{3\sqrt 3-1}<1.
$$
This proves the envelope. By the odd-order theorem $g(n)=S(n)$ for
odd $n$.

## Comparing the envelope for all $m\ge27$

Put $\alpha=1/(6L^2)$, $\beta=1/(6M^2)$, and $t=V/(U+V)$.
The cubic part of the envelope is $(U+V)^3P(t)$, where
$$
P(t)=\alpha(1-t)^3+\beta(t^3+9(1-t)t^2).
$$
Fix $n$ with at least two prime divisors. Then $V\ge M$. On
$0\le t\le1/5$, the polynomial decreases, and hence the cubic
part is at most $m^3P(M/m)$ for $U+V\le m$. To verify the last
comparison, $t\ge M/m$, $P(t)>0$, and $(U+V)^3\le m^3$.
On $1/5\le t\le1$ the Bernstein coefficient bounds on the eight
subintervals of length $1/10$ give
$$
P(t)\le 106119869/1978032000.
$$
For a cubic $P$ on $[l,r]$ these four coefficients are $P(l)$,
$P(l)+(r-l)P'(l)/3$, $P(r)-(r-l)P'(r)/3$ and $P(r)$. The computation
evaluates the four coefficients and verifies the bound. It also
checks monotonicity of $P$ on $[0,1/5]$.

Write $J(m)=2m^3/27-4m^2/9+2m/9-2$, a lower bound on $\log_2 g(2^m)$ by Higman's construction. In both regions, the cubic bound plus $3m/2$ is below $J(m)-m-2$ for all $m\ge27$. For the first region, the gap at $m=27$ exceeds $m+2$, and the derivative exceeds one there and increases. For the other region, the gap after subtracting $m+2$, divided by $m^2$, increases and is positive at $m=27$. The computation verifies the inequalities with rational coefficients. There are at most $2^m$ orders, so these mixed orders contribute less than $2^{J(m)-2}$ in sum. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

## A bound by Frattini rank for prime powers

For a fixed Frattini rank $d$, a group of order $p^j$ has a
presentation on $d$ generators with at most $d(d+1)/2+d(j-d)$
relators. At $j=d$ use the elementary abelian presentation. At
$j>d$ the class equation gives a central subgroup of order $p$ in
the Frattini subgroup. Quotienting by it preserves the rank. Lift the
quotient generators and record each relator's value in the kernel.
The lifted presentation adds a kernel generator $z$, its power
relation, and its $d$ centrality relations. Some old relator $w$ has
nontrivial value $z^a$. Otherwise the lifts would define a section,
although they generate the full group by the defining property of
the Frattini subgroup. With $ab\equiv1\pmod p$, replace $w=z^a$ and
$z^p=1$ by $z=w^b$ and $w^p=1$. Eliminating $z$ gives the claimed
increase of at most $d$ relators. This presentation gives the full
group because it surjects onto the group and its order is at most
the quotient order times $p$.

Recording the old relator values also bounds the number of these
extensions of a fixed quotient by $p^{d(d+1)/2+d(j-d)}$ at quotient
order $p^j$. Multiply for $j=d,\ldots,e-1$ and sum over ranks to get
$$
g(p^e)\le\sum_{d=1}^e p^{ed(e-d)/2}\le e\,p^{e^3/8}.
$$

## Finite verification for $21\le m\le26$

If 3 is absent the envelope gives $m^3/(6M^2)+3m/2$. Its margin over
the needed upper bound is checked at $m=21$ and increases after
normalizing by $m^2$. Such mixed orders contribute less than
$2^{J(m)-3}$.

When 3 divides $n$, list its distinct primes in increasing order
$p_1=3,p_2,\ldots,p_k$, with exponents $e_i\ge1$. For each coordinate
let $\ell_i$ be an exact rational lower bound on the logarithm of the
$i$th odd prime, computed using the bit length of its 1000th power.
Then $x_i=\log_2 p_i\ge\ell_i$. The exponent tuples passing
$\sum e_i\ell_i\le m$ form a finite list. For each tuple, bound $x_1$
above by $\ell_1+1/1000$ and take the remaining weights in the
enlarged simplex
$$
x_i\ge\ell_i\quad(i\ge2),\qquad
\sum_{i\ge2}e_i(x_i-\ell_i)\le m-\sum_i e_i\ell_i .
$$

The recurrence for solvable groups, with the sum over ranks for pure
prime powers as its terminal input, is a finite sum of exponentials
of linear functions of the weights $x_i$. The coefficients in those
linear functions are nonnegative. Thus the recurrence is convex and
nondecreasing in each weight. Fixing $x_1$ at
its upper estimate, a maximum on the enlarged simplex occurs at a
vertex. The lower corner need not be checked because every weight
is monotone. The other vertices spend the entire available increase
at one coordinate. Evaluate the recurrence at each vertex, rounding
up each base-two exponent before evaluating its power. This gives an
integer bound even though the vertex weights are rational. The computation
checks each maximum against the exact Higman lower bound and allows
an additional factor $2^{m+3}$. Hence the mixed orders divisible
by 3 contribute less than one eighth of the exact lower bound.
The two finite-segment mixed-order contributions together cost less
than one quarter of the lower bound.

## Prime powers and the trivial group

For $e\ge2$ one has $g(p^e)\le e\,p^{e^3/8}$ from the same rank
count. There are at most $(m/L)2^{m/2}$ odd prime powers of exponent
at least two not exceeding $2^m$, by counting separately for each
$e$. Their total has logarithm at most
$m^3/(8L^2)+m/2+2\log_2(m/L)\le m^3/(8L^2)+m/2+m/L$.
The bound is below $J(m)-2$ at $m=21$, and the normalized margin
increases. Prime orders and the trivial group contribute at most
$2^m$, also smaller than $2^{J(m)-2}$. Altogether the odd orders
contribute less than the claimed lower bound at every $m\ge21$.

Run the [exact arithmetic check](odd_order_comparison.py) with Python 3.10 or later. Its Higman lower bound is evaluated by the adjacent [group-count helper](cohomology_12288.py).
