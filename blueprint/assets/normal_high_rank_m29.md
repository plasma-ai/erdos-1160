# Normal Sylow ranks sixteen through twenty-seven at order 402653184

The [integer computation](normal_high_rank_m29.py) bounds the combined
rank-sixteen through rank-twenty-seven contribution to groups of
order $3\cdot2^{27}$ with a normal Sylow subgroup. The subtotal has
base-two logarithm $1425.042184$ and is below $2^{-16}$ times the
Higman lower bound at parameters $(19,10)$.

## The rank-sixteen lift

Let $P$ be nonabelian of order $2^{27}$ and generator rank sixteen.
Quotient by a subgroup of order two inside its last nontrivial
lower central layer. The kernel lies in the derived subgroup, so the
quotient has the same generator rank. For a quotient $Q$ of order
$2^{26}$, use $k=\log_2|Q'|$, the class $c$, the generator rank $f$
of the first commutator layer, and excess $s=26-16-k$. The existing
cohomology estimate for this profile bounds the number of central
lifts. Include the cyclic first-layer improvement when $s=2$.

Use the [four refined Frattini seed bounds](normal_ranks_fourteen_fifteen_m28.md)
for the quotient profiles. For the distinguished larger-excess
profiles, take the minimum with the
[direct seed count](larger_excess_seed_m27.md). For class-three
profiles of excess zero or one, take the minimum with the whole-layer
bound. At excess zero also apply the rectangular action bound, using
the wide-layer or thin-layer estimate according to the dimension
of the third layer.

There are two additional class-two cases. At $(k,c,f)=(10,2,10)$,
the elementary abelianization implies $\Phi(Q)=Q'$ and the class-two
commutator pairing makes $Q'$ elementary abelian. The count of these
quotients is at most the rectangular shear orbit count for relation
subspaces of codimension ten. At $(9,2,9)$, the abelianization
is $C_4\times C_2^{15}$. Its exterior square is elementary, so the
commutator map gives an elementary derived subgroup. This central
kernel lies in the Frattini subgroup. Transgression
therefore counts the quotient seeds by subspaces of dimension nine
in $H^2(C_4\times C_2^{15},\mathbb F_2)$. This space has dimension
$\binom{17}{2}$ by the abelian universal coefficient computation.

Multiply each of the distinguished seed counts by its profile lift
bound. For the remaining profiles, multiply the applicable seed
count by the maximum lift bound among its profiles. Add the abelian
groups at order $2^{27}$ by partitions.

## Higher ranks

At rank seventeen the Frattini subgroup has order $2^{10}$. Apply
the refined Frattini bound and replace the elementary central term
by the existing shear orbit count. At rank eighteen do the same
with the Frattini-512 count. Ranks nineteen through twenty-seven
have Frattini subgroup order at most $2^8$. Use the parameterized
small-Frattini formulas with the same rectangular shear subgroup.
For every rank $d$ multiply by $2^d+|\operatorname{GL}(d,2)|_3$ to
bound the groups with a normal Sylow subgroup.

~~~sh
python3 -B normal_high_rank_m29.py
~~~
