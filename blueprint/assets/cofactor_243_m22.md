# Groups of order 3981312

Let $n=3981312=243\cdot 2^{14}$. Burnside's theorem makes
every group of this order solvable. The
[integer computation](cofactor_243_m22.py) gives $g(n)<2^{535}$.

For each order $q$ dividing $n$, start with the smaller of the
[generic elementary abelian extension bound](minimal_normal_65536.md)
and the bound from the
[generic screen and its dedicated smaller-order inputs](screen_4194304.py).
For a prime power also use the rank-specific Sylow count.
For a mixed $q$ allow the additional bound
$$
\sum_{p^r\mid q,\,r\ge1} U(q/p^r)\,E_p(q/p^r,r),
$$
where $E_p(h,r)$ is the action and cohomology factor for
extensions of a quotient of order $h$ by $C_p^r$. Define
$U(q)$ as the least available upper bound and $U(1)=1$.
The recursion is over proper divisors and the upper bound
follows by choosing an elementary abelian minimal normal
subgroup. At the top order $n$ use the same sum. Earlier
dedicated bounds only enter at proper quotients.

The largest individual contribution is from $C_2^2$, with
quotient order 995328 and upper exponent less than 535. The
combined upper exponent is $534.8822180085366$. Integer cross
multiplication puts this below the Higman lower bound for
$g(2^{22})$ with parameters $(14,8)$.
