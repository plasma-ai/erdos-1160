# Prime odd parts at least five at comparison exponent 26

The groups of order below $2^{26}$ whose odd part is prime and at
least five have total count less than $H/32$, where $H$ is the
maximum Higman lower bound for $g(2^{26})$. The
[exponent-25 proof](prime_odd_parts_m25.md) applies with
the higher cutoff. Its kernel orders now reach $2^{23}$. The
[normal Sylow calculation at odd part three](cofactor_three_m25.md)
gives a separate integer rank bound at order $2^{23}$ before
multiplication by each Sylow weight. Divide each weighted bound
by its exact integer weight to recover this bound.

For neither normal Sylow case with odd part $q$, write $2^j$ for
the Sylow 2-order after quotienting by the normal 2-core, and put
$b=j+\lceil\log_2q\rceil$. The quotient proof gives $j\ge1$ and
$j\le\nu_2(q-1)$. At $b=5$, the only pairs $(q,j)$ are
$(5,2),(11,1),(13,1)$. At $b=6$, they are $(13,2),(17,1),(19,1),
(23,1),(29,1),(31,1)$. Thus these two layers have respectively
three and six choices. The remaining layers retain the estimate
of $2^b$ choices. The [exact computation](prime_odd_parts_m26.py)
gives base-two exponent below $1004$ for the combined upper bound
and checks the comparison with $H/32$ by fractions.
