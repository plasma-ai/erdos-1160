# Reducing the composite solvable count at comparison exponent 25

Let $H$ be the Higman lower bound on $g(2^{25})$, maximized over the
Frattini rank at order $2^{25}$. For solvable groups with orders strictly
between $2^{24}$ and $2^{25}$ and with composite odd part, an
[exponent-type screen](composite_type_screen.py) leaves only 500
numerical orders. Outside those orders each count is smaller than
$H/2^{30}$. Since the upper half contains fewer than $2^{23}$ even
orders, their total is below $H/128$.

## Bounds on an exponent type

Write an even order as $2^a p_1^{e_1}\cdots p_s^{e_s}$ with
$p_1<\cdots<p_s$ odd primes, $a\ge1$, and $\sum e_i\ge2$. Every
nontrivial solvable group is an extension by some elementary abelian
minimal normal subgroup. Suppose the kernel is $C_p^r$, the quotient
has $p$-valuation $u$, and the sum of its remaining prime exponents is
$z$. A generating tuple formed from the Sylow subgroups has at most
$u$ generators from the Sylow $p$-subgroup and at most $z$ others.
After conjugating the Sylow $p$ image into a fixed Sylow subgroup of
$\operatorname{GL}(r,p)$, the number of actions is at most
$p^{u\binom r2+r^2z}$. Odd-to-$p$ index restriction in cohomology gives
the factor-system bound $p^{r\binom{u+1}{2}}$. Thus at most

$$p^{ur(u+r)/2+r^2z}$$

extensions arise for each quotient. Sum over all choices of $(p,r)$.
At a pure prime-power order use the rank bound
$g(p^e)\le\sum_{d=1}^e p^{ed(e-d)/2}$. The
[odd-order comparison](odd_order_comparison.md)
contains proofs of these two estimates. The recurrence uses the
unrounded upper bounds in the convexity argument below.

For a fixed exponent type $(a,e_1,\ldots,e_s)$ this gives a positive
sum of exponentials of linear forms in $x_i=\log_2 p_i$. Hence it is
convex. If $\ell_i$ is a rational lower bound on the logarithm of the
$i$th odd prime, all actual weight vectors lie in the simplex

$$x_i\ge\ell_i,\qquad\sum_i e_i x_i\le25-a.$$

The computation takes $\ell_i$ to be one thousandth of the bit length of
the thousandth power of that prime, minus one thousandth. The sum
of the first eight lower weights already exceeds 25. Hence all
possible exponent types fit in the list. For a fixed type the
maximum over this simplex occurs at a vertex. Every term is
nondecreasing in each $x_i$, so one need only test the vertices that
spend all spare weight on one coordinate. Test these vertices in
exact arithmetic by rounding up each exponent when evaluating its
power of two. This bounds the original unrounded recurrence and
therefore all orders of that type.

## The explicit orders

For each type that fails this test, enumerate strictly increasing
odd primes subject to $2^a\prod_i p_i^{e_i}<2^{25}$. At any step the
unassigned primes are all at least three, so dividing out their
minimal product and taking an integer root supplies a finite
upper bound for the current prime. Test primality by trial division
and retain precisely the orders above $2^{24}$. This gives the 500
explicit orders tested by the [solvable comparison](solvable_composite_m25.py).

The generic Fitting estimates from the preceding exponent bound
484 of these orders with total upper exponent less than 885. The
sixteen exceptions consist of nine doubled orders from $m=24$ and
seven other orders. The numerical screen keeps these separate so
their individual proof bounds can be substituted.
