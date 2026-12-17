# The full cumulative comparison at m=18

Let $g(n)$ count isomorphism classes of groups of order $n$.
Then
$$
\sum_{1\le n<262144}g(n)<g(262144).
$$
Together with the [preceding comparisons](cumulative_131072.md),
this verifies the proposed starting range of Question 22.18
of Blackburn, Neumann and Venkataraman through $m=18$.

Use the disjoint-family count from that proof with quotient
dimension eleven and central Frattini dimension seven.
Taking a direct product with $C_2$ supplies an injection from
the isomorphism classes of order 131072. The Higman groups
without a central involution outside their Frattini subgroup
are disjoint from that image. The same subtraction of bad maps
gives at least
$$
94621697134400985260960871114828262542439887121741356438172066798187644631613109389021718
$$
additional isomorphism classes of order 262144.

Add the [m=18 bounds](order_262144.md) to the earlier bounds on
nonpowers of two. Each of the seventeen earlier powers of
two below 131072 contributes at most $g(65536)$ by repeated
direct-product injection. Sum the rank bounds in the
[order 196608 proof](order_196608.md) without the Sylow action
weights to bound $g(65536)$. The
[integer computation](cumulative_262144.py) obtains
$$
\sum_{\substack{1\le n<262144\\n\ne131072}}g(n)
\le92100264361481478130134012921820043359251524386267979352877477078536047058789050488630446.
$$
This is strictly below the disjoint-family lower bound.
The direct-product image supplies the missing contribution
of $g(131072)$.
