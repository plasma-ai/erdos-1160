# Normal Sylow ranks fourteen and fifteen at order 402653184

The [integer computation](normal_ranks_fourteen_fifteen_m29.py) bounds
the contributions of ranks fourteen and fifteen to groups of order
$3\cdot2^{27}$ with a normal Sylow subgroup. Their weighted bounds
have base-two logarithms $1433.017141$ and $1433.806999$.
The combined logarithm is $1434.465463$, below $2^{-8}$ times
the Higman lower bound with parameters $(19,10)$.

Use the [class-specific Frattini-1024 seed counts](normal_ranks_fourteen_fifteen_m28.md)
and the grouped central lift recurrence to reach order $2^{27}$.
For excess at most one, group consecutive elementary kernels
within the same lower central layer. Put a separate count at the
largest class-three quotient of order at least $2^{d+10}$ when a
path contains one. The class-three seed uses the whole-layer
Gaussian bound and, when the abelianization is elementary, the
appropriate rectangular action bound. In particular, the first
commutator ranks four and five at derived order $2^{10}$ use the
[normalized rank-four count](rank_two_pivot_seed_m28.md) and
the [normalized rank-five count](normalized_class_three_m29.py).
Ranks with third layer of width one or two also use the narrow
third-layer estimate. The grouped lifts use the
[rank-four multiplier estimate](rank_four_pencil_m28.md).

For larger excess, use the smaller of the one-step central lift
bound and the bound grouping consecutive central abelian kernels.
The computation also applies the direct seed counts for higher excess
and for elementary abelianization of class four or higher. Count
the class-two profiles of excess zero and one separately. At
excess zero the Frattini subgroup is central elementary of order
$2^{10}$, so use the rectangular shear orbit count. At excess one
the derived subgroup is central elementary of order $2^9$, so
use the transgression Gaussian count over the fixed abelianization
$C_4\times C_2^{d-1}$.

## One order-four factor in a central Frattini subgroup

The class-at-most-two seed pool replaces its raw central term for
$K=C_4\times C_2^8$ with a smaller upper bound. Let $T=2K$, let
$Q=P/K\cong C_2^d$, and write $R=\binom{d+1}2$. Doubling gives a
nonzero functional $u:K/T\to T\cong\mathbb F_2$. The image of
its dual vector under transgression is a nonzero square-only class
$\lambda$ in $H^2(Q,\mathbb F_2)$. Indeed, commutators have order
at most two since $Q$ is elementary and $K$ is central, so $u$
annihilates their images in $K/T$. The transgression is injective
because $K/T$ lies in the Frattini subgroup of $P/T$.

Normalize $\lambda$ by the action of $\operatorname{GL}(d,2)$ on
the space of square-only classes. There are
$\genfrac{[}{]}{0pt}{}{R-1}{8}_2$ possible nine-dimensional
transgression images containing this fixed vector. Any two
injections with the same image and the same image of $u$ differ
by a basis change preserving $u$. The induced automorphism of
$K/T$ lifts to $K$, since the elements that lift to order-two
elements are exactly $\ker u$ and a basis outside that kernel
can be lifted to an order-four generator. For a fixed projected
class in $H^2(Q,K/T)$, the map from $H^2(Q,K)$ has fibers of size
at most $|H^2(Q,T)|=2^R$ by the coefficient exact sequence.
Consequently the central Frattini contribution for this type is
at most $\genfrac{[}{]}{0pt}{}{R-1}{8}_2\,2^R$.

Multiply each rank bound by $2^d+|\operatorname{GL}(d,2)|_3$.

~~~sh
python3 -B normal_ranks_fourteen_fifteen_m29.py
~~~
