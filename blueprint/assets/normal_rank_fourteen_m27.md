# Rank-fourteen normal Sylow contribution at order 100663296

The [integer computation](normal_rank_fourteen_m27.py) bounds the groups
of order $3\cdot2^{25}$ with a normal Sylow subgroup and a Sylow
2-subgroup of rank fourteen. The bound has base-two logarithm
$1130.290457$ and is below $2^{-13}$ times the Higman lower bound
at parameters $(17,10)$.

Let $P$ be a nonabelian rank-fourteen group of order $2^{25}$.
Quotient by a subgroup of order two in the last nontrivial lower
central layer. This gives a central extension of a rank-fourteen
group of order $2^{24}$ whose Frattini subgroup has order $2^{10}$.
Let $(k,c,f)$ be the quotient profile, where $k$ is the logarithm
of its derived subgroup order, $c$ is its class, and $f$ is the
rank of its first commutator layer. Apply the previous cohomology
exponent bounds, including the cyclic first-layer refinement when
$c\ge3$, $f=1$, and $24-14-k=2$.

For the profiles $(10,3,4)$ and $(10,3,5)$, bound quotient
counts by the class-three rectangular action argument. Use the
class-four first-rank-four argument at $(10,4,4)$ and the
whole-layer count with slack two at $(8,3,2)$. All four seed
counts are evaluated at rank fourteen.

Pool the remaining profiles of class at least three and apply
the largest lift exponent in this pool. A group's derived subgroup
is contained in its Frattini subgroup, so these quotients have
noncentral Frattini subgroup. The refined Frattini-1024 seed
count contains the Gaussian coefficient
$\genfrac{[}{]}{0pt}{}{105}{10}_2$ exclusively for elementary
central Frattini subgroups. Subtract this coefficient from the
seed count for the higher-class pool. The class-at-most-two pool
uses the full seed count and its own maximum lift exponent.

Add the abelian rank-fourteen target groups and multiply by the
normal-Sylow weight $2^{14}+|\operatorname{GL}(14,2)|_3$.

~~~sh
python3 -B normal_rank_fourteen_m27.py
~~~
