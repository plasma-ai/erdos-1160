# Ranks one through nine for comparison exponents 30 through 52

For each integer $30\le m\le52$, consider groups of order $3\cdot2^{m-2}$
with a normal Sylow subgroup and with Sylow 2-subgroup of rank at most
nine. Their total is below $2^{-37}$ times the Higman lower bound for
$g(2^m)$ with quotient dimension $\lfloor(2m-1)/3\rfloor$.

The [integer computation](normal_low_ranks_30_to_52.py) uses the recurrences
in [`normal_low_ranks_m27.py`](normal_low_ranks_m27.py) with kernel order exponent $m-2$. At ranks
two through eight, the earlier seeds, cohomology bounds and restrictions
on central quotient profiles apply for every kernel exponent in the
range. At rank nine the separated class-three and cyclic-first-layer
counts use the same seed formulas. The grouped class-four lifts allow
every width of the elementary central layer up to the target order.
The terminal abelian counts and all lift lengths use the new kernel
exponent. The normal Sylow action factors depend only on the rank.

The computation makes one exact integer comparison at each exponent. The
closest comparison is at $m=30$, where the subtotal has base-two
logarithm $1573.684289226$ and the Higman lower bound has logarithm
$1611.583126399$.

## Uniform continuation

The same comparison holds for every $m\ge30$. If a kernel has order
$2^n$ and rank $d\le9$, write $2^k$ for its derived order. Its
abelianization has multiplier of order at most $2^{(d-1)(n-k)/2}$.
Indeed, each pair of cyclic factors of orders $2^a,2^b$ contributes
$\min(a,b)\le(a+b)/2$ to the multiplier exponent. The tensor factors
in the multiplier bound contribute at most $dk$ bits, because the
second tensor factor is a quotient of the abelianization and has
rank at most $d$. The multiplier bound subtracts $k$ bits and the
universal coefficient sequence adds $d$. Hence, for $n\ge28$,
$$
\dim H^2(P,\mathbb F_2)
\le(d-1)(n+k)/2+d\le8n-27.
$$
For the last inequality use $k\le n-d$ and maximize over $d\le9$.

Each kernel of order $2^{n+1}$ has a central involution in its
Frattini subgroup, so a central quotient preserves $d$. Apply the
cohomology upper bound to the quotient of order $2^n$. The normal
Sylow weights also depend only on $d$. Starting with the bound
$2^{1574}$ at $m=30$ yields the upper exponent
$1574+4q^2+193q$ at $m=30+q$.

Write $J(m)=2m^3/27-4m^2/9+2m/9-2$. It is a lower exponent for the
Higman bound with $d=\lfloor(2m-1)/3\rfloor$ and $w=m-d$. In fact,
$\binom{d+1}{2}w-d^2-w^2-1$ is a lower exponent since the numerator
product of the Higman ratio exceeds $2^{\binom{d+1}{2}w-1}$ and the
denominator is below $2^{d^2+w^2}$. At $m=3v+r$ the difference between
this lower exponent and $J(m)$ is $(v-3)/3$, $v/3+4/27$ or $20/27$
for $r=0,1,2$ respectively. These are positive in the range.

At $m=38+u$, the polynomial $J(m)-1574-4q^2-193q-37$ has
coefficients $493/27,929/27,76/9,4/9$ in the basis
$1,u,\binom u2,\binom u3$. The coefficients are positive, so this
polynomial supplies the comparison for all $m\ge38$. The exact
computation supplies the comparisons at $30\le m\le37$.

~~~sh
python3 -B normal_low_ranks_30_to_52.py
~~~
