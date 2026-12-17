# Joint depth and leading-map bounds for finite 2-group kernels

Use the notation of the [finite kernel bound](middle_solvable_shells.md#an-exact-finite-upper-bound-on-g2n).
For $19\le n\le140$ the computation combines the exact depth calculation
with a separate estimate of the leading alternating map. The latter
estimate matters when the Sims rank is close to the Frattini rank and
the second-layer rank is small.

## Improved counts for the leading map

Put $h=s-1$, $L=\binom d2$, and $r=d(P'/\gamma_3(P))$.
In the strictly nonsaturated case $r<\binom h2$, let $N_2$ be
the upper exponent on possible leading maps, with the defining
pairs fixed. The map is determined by its dual $r$-space
in the $L$-dimensional space of alternating forms, so the
unrestricted Gaussian bound gives $N_2\le r(L-r)+2$.

The [strict finite kernel proof](low_rank_strict_finite.md)
provides three improvements used here. If
$\nu=\binom h2-r$ is between one and three, stratify the low-rank
span by its dimension and then by the rank-two span within it.
The union of the isotropic loci covers the Grassmannian, giving
the inequalities in that proof for the smallest possible rank-two
span. If $2h-r\ge13$, the same proof gives an $h$-space of
forms with a common exterior factor. Count its common line,
the rank-$h$ subspace of a $(d-1)$-space, and its extension to
an $r$-space. Finally, for $s=d$ each rank-two form covers three
hyperplanes and all higher ranks cover none. Counting tuples of
independent rank-two forms gives an upper exponent
$d^2+(r-h)(L-r)+2$. If also $r=d-1$ and $d\ge8$, all nonzero
forms have rank two and share a common exterior factor, which
gives the stronger exponent $d$. Use the best applicable leading-map
exponent. [Saturated incidence bound, Li and Qiao, Lemma 8.2](https://arxiv.org/html/2610.14509v3#S8.Thmtheorem2) · [Leading-map bounds](../binary_leading_map_bounds.md)

## Combining with the depth maximum

For each fixed Sims record with parameters $d,u,t,s,r$, the joint
presentation exponent before the breadth term and the multiplicity
correction is at most $(d^2u+du)/2-r^2-e+\binom t2+(d-1)\delta$.
Before its breadth saving, the first branch of (54) counts full-layer
values with exponent $(L-r)v$. This splits into $r(L-r)$ bits for
leading residues and $(L-r)(v-r)$ bits for lifts. In the breadth
transition for $i=2$ the saving
for this part can be at most $\binom{d-s}{2}b_2$. Therefore one
may add
$$
\min\left(0,N_2-r(L-r)+\binom{d-s}{2}b_2\right)
$$
to the first transition's cost and optimize over all its admissible
next layers and breadth values. The subsequent transitions are
unaffected because their bounds hold uniformly for the fixed
leading map. At $t=0$ the correction is $\min(0,N_2-r(L-r))$.
This is the same leading-map adjustment as in the
[strict finite kernel proof](low_rank_strict_finite.md#exact-breadth-optimization).
[Li and Qiao, Remark 4.4 and equation (54)](https://arxiv.org/html/2610.14509v3#S4.Thmtheorem4) · [Equations (86) and (87)](https://arxiv.org/html/2610.14509v3#S6.E86)

Use this combined map and depth upper bound as an alternative
to the exact depth bound with the multiplicity saving $D$.
The leading-map savings and the multiplicity saving both use the
leading commutator coordinates, so the computation minimizes over the
two complete bounds. The common fixed-profile allowance covers
the metadata in either case. It also retains the previous bound
from independently counting the alternating map and its higher lifts.

The exact C++ computation outputs quarter-bits. Run it with a C++17
compiler from this directory.

These commands use [`map_depth_finite_kernels.cpp`](map_depth_finite_kernels.cpp).

~~~sh
c++ -std=c++17 -O3 -Werror map_depth_finite_kernels.cpp -o ./erdos1160-map-depth
./erdos1160-map-depth 19 140
~~~
