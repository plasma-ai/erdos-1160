# Normal Sylow counts at ranks fifteen through twenty-five

For a Sylow 2-subgroup $P$ of order $2^{25}$ and rank $d$, the
number of isomorphism types of groups of order $3\cdot 2^{25}$ with
that Sylow subgroup and with a normal Sylow subgroup is at most
$2^d+|\operatorname{GL}(d,2)|_3$. Apply this weight to each kernel
bound. The subtotal for ranks fifteen through twenty-five is less
than $2^{-26}$ times the Higman lower bound with parameters $(17,10)$.

At rank fifteen use the [Frattini-1024 refinements](normal_rank_thirteen_m26.md)
with quotient rank fifteen. In the case of a central elementary
Frattini subgroup, the bound contains the Gaussian coefficient
$\genfrac{[}{]}{0pt}{}{120}{10}_2$. Replace it by the rectangular
shear orbit count with parameters $(15,10)$. At rank sixteen use the
Frattini-512 bound and make the same replacement of
$\genfrac{[}{]}{0pt}{}{136}{9}_2$ by the count at $(16,9)$.
For a central elementary Frattini subgroup of dimension $w$, the
groups arise from relation subspaces of codimension $w$ in the
square and commutator space of dimension $\binom{d+1}{2}$.
Changing basis on $P/\Phi(P)$ preserves the isomorphism type, so
an orbit count for the rectangular shear subgroup is an upper bound.
All terms for other Frattini types and actions retain their bounds.

At ranks seventeen through twenty-five the Frattini subgroup has
order at most $2^8$. Use the small-Frattini formulas with first rank
seventeen and the rectangular shear count in both versions of the
elementary central case.

Run the exact integer check from the directory containing this file.

These commands use [`normal_high_rank_m27.py`](normal_high_rank_m27.py).

~~~sh
python3 -B normal_high_rank_m27.py
~~~
