# Finite rank bounds with defining commutator savings

Use the [joint depth and leading-map bound](map_depth_finite_kernels.md)
with the more precise [depth transitions](strict_high_smaller.md#exact-depth-transitions).
The [generator](ordinary_depth_defined_rank_bounds.cpp) computes
an upper exponent in quarter-bits for the number of groups of order
$2^n$ at each fixed Frattini rank. It uses the same elementary bound,
first-layer profile metadata, and leading-map alternatives as the
fixed-rank computation. The change is to the ordinary depth count.

## A depth transition

Use a Sims core of size $s$. At source layer $i$ let $x=s_i$
be the logarithmic size and $R$ the total size of the later layers.
Write $y=s_{i+1}$ for the size of the next layer. For any feasible
breadth $b$, the generator uses
$$
(F_i-e)(R-y)+\min\{s b(x+y-b+1),(sx-e)y\}
 -\binom{d-s}{2}b-p(x)
$$
plus the optimal later contribution. Here $F_i=sx$ for $i\ge3$,
$e=y$ when all lower central layers beyond the first are elementary,
and $e=1$ otherwise. In the latter case use $x$ as an upper bound
for the rank of the current layer. The power saving $p(x)$ is
$\binom{x}{2}$ in the elementary case and at least
$\binom{x}{2}-\lfloor(x-1)^2/4\rfloor$ otherwise. A terminal layer
contributes just $-p(x)$.

The $e$ defining commutator positions have all their coordinates
fixed, since they specify the selected higher generators, and they
lie in the core bracket list. Hence they reduce the positive-excess
array from $F_i(R-y)$ to $(F_i-e)(R-y)$. They also give the second
leading bracket bound in the minimum. The first uses the breadth
map count. Neither changes the outside-to-outside index set that
yields the saving $\binom{d-s}{2}b$. The power saving uses the
same-layer term in Theorem 3.1, bounded above by
$(r_i-1)(x-r_i)\le\lfloor(x-1)^2/4\rfloor$. These statements use
the ordinary depth count and require no strict nonsaturation assumption.
[Li and Qiao, Theorem 3.1](https://arxiv.org/html/2610.14509v3#S3.Thmtheorem1) · [Propositions 4.2 and 4.3](https://arxiv.org/html/2610.14509v3#S4.Thmtheorem2) · [Proposition 5.10](https://arxiv.org/html/2610.14509v3#S5.Thmtheorem10)

If $\delta=n-d-\log_2|\gamma_2|\le1$, the abelianization has
at most one cyclic factor of order four and the remaining factors
are killed by two. All commutators in the associated graded lower
central ring are then killed by two, since each generating bracket
contains a factor of order two or vanishes by alternation. Thus
all lower central layers beyond the first are elementary abelian.
The transition ranges are $1\le y\le\min(R,sx)$ and
$\lceil y/s\rceil\le b\le\min(x,y)$, which follow from generation
by core brackets and the definition of breadth.

## First transition and leading maps

For $i=2$ the logarithmic layer size is $v$ and its rank is $r$.
Keep $v$ in the ranges and use $r$ in the two leading bracket
bounds. Replace $F_i$ by the selected weight-two relation count
$$\sum_{k=1}^s\left[r-\max\left(0,k-2,\binom{k-1}{2}-\binom{s}{2}+r\right)\right].$$
The defining positions occur within these selected relations.
No power saving is used at this initial transition since the
base exponent counts the weight-two powers separately. When
$\delta\le1$ and the initial breadth is one, the
[rank-one adjoint argument](strict_high_smaller.md#rank-one-adjoints)
restricts $y$ to at most two.

The alternative branch using a smaller leading-map count adds the
same conditional adjustment $\min(0,N_2-r(L-r)+\binom{d-s}{2}b)$
as the [map and depth bound](map_depth_finite_kernels.md),
where $L=\binom d2$. It omits the separate multiplicity saving in
this branch. Here the bound for an $h$-dimensional common-factor
subspace in an $r$-dimensional hollowing space uses
[the threshold $2h-r\ge10$](strict_nonsaturation_star.md).
The same fixed-profile allowance covers the recorded data for
each of the alternative counts. The original coarse bounds remain
upper bounds and still justify pruning against the current maximum.

The generator sums ranks separately. It takes a maximum with
$2^n$ for the abelian types and allows one more bit to add them.
The elementary rank bound caps the total. Ranks one and $n$
give one isomorphism type each.
