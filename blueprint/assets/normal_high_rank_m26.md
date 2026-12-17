# Normal Sylow counts at ranks fourteen through twenty-four

For a Sylow 2-subgroup $P$ of order $2^{24}$ and generator rank $d$,
use the usual normal-Sylow weight $2^d+|\operatorname{GL}(d,2)|_3$.
At rank fourteen the Frattini subgroup has order $2^{10}$. Apply the
rank-one elementary action conjugacy count from the preceding
comparison's [rank-eleven calculation](normal_rank_eleven_m25.md)
with generator rank fourteen.

At rank fifteen the Frattini subgroup has order $2^9$. In the
Frattini-512 calculation, the elementary abelian trivial-action term
counts relation subspaces of codimension nine in the square and
commutator space of dimension $\binom{16}{2}$. Changes of basis on
$P/\Phi(P)$ act on these subspaces and preserve the group isomorphism
type. Apply the existing rectangular shear orbit count at $(d,w)=(15,9)$
to this term. Its smaller value can replace the Gaussian coefficient
in the Frattini-512 bound. The counts for the other actions and
Frattini groups retain their validity.

For ranks sixteen through twenty-four the Frattini order is at most
$2^8$. Apply the existing small-Frattini formulas with first rank
sixteen and substitute the rectangular shear orbit calculation in
both elementary central cases, as at the preceding comparison order.

The weighted subtotal is less than $2^{-20}$ times the Higman lower
bound with parameters $(17,9)$. Run the exact computation from the
directory containing this file.

These commands use [`normal_high_rank_m26.py`](normal_high_rank_m26.py).

~~~sh
python3 -B normal_high_rank_m26.py
~~~
