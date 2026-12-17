# Prime odd parts at least five at exponent 28

The number of groups of order below $2^{28}$ with prime odd part
at least five is less than $H/32$, where $H$ is the Higman lower
bound on $g(2^{28})$ with dimensions $(18,10)$.

Use the [prime odd-part estimate](prime_odd_parts_m25.md) with
comparison exponent 28. Its rank-indexed bounds for 2-groups are
needed through exponent 25 because the odd part is at least five.
For exponent 25 the [normal Sylow calculation](cofactor_three_m27.md)
gives the pure kernel count at rank $d$ multiplied by
$2^d+|\operatorname{GL}(d,2)|_3$. Divide the bound by this weight
exactly at each rank and use the [previous rank bounds](prime_odd_parts_m27.md)
at lower exponents. The [integer computation](prime_odd_parts_m28.py)
adds the four prime subtotals and checks the inequality.
