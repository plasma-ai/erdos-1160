# Prime odd parts at least five at comparison exponent 27

The [prime odd-part bound at exponent 26](prime_odd_parts_m26.md)
applies with the cutoff raised to $2^{27}$. The 2-core orders now
reach $2^{24}$. The [normal Sylow calculation at exponent 26](cofactor_three_m26.md)
bounds the number of 2-groups of order $2^{24}$ at each generator rank
after multiplication by its Sylow weight. Divide each weighted bound
by that exact integer weight to obtain the kernel count.

Use the counts of three and six choices for the neither-normal
quotients with bit budgets five and six, respectively. All other
quotient bounds and the cofactor-five and cofactor-seven arguments
are as in the preceding comparison. The [integer computation](prime_odd_parts_m27.py)
checks that the subtotal is below $H/32$, where $H$ is the Higman
lower bound with parameters $(17,10)$.

~~~sh
python3 -B prime_odd_parts_m27.py
~~~
