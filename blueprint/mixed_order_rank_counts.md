# Rank bounds for the finite mixed-order comparison

The [finite rank generator](mixed_rank_generator.cpp) applies the same presentation inequalities as the [layer count](binary_kernel_presentation.md), using integer upper exponents. It runs at all ranks $d$ of orders $2^n$ with $19\le n\le98$. The only inputs to its optional restriction on leading maps are the [incidence bounds](mixed_incidence_fast.py).

## Exponent at a fixed profile

Write $s$ for the Sims core rank, $u=\log_2|P'|$, $v$ and $r$ for the log size and rank of the second layer, $t=u-v$, and $\delta=n-d-u$. The first two power and initial commutator arrays cost at most
\[
 \binom{d+1}{2}u-r^2-(v-r)+(d-1)\delta .
\]
Indeed the main factor of the layer count has exponent $(\binom{d+1}{2}-r)u+rt$. The same-layer power costs in the first two layers add at most $(d-1)\delta+(r-1)(v-r)$. The sum of higher-layer cross power costs and same-layer costs is at most $\binom t2$. For a higher layer of size $x$, this includes a same-layer allowance $\binom x2$. The true power term is at most $(k-1)(x-k)\le\lfloor(x-1)^2/4\rfloor$ for actual rank $k$. If all layers are elementary it is zero. This proves the power savings in the depth calculation. When $\delta\le1$, all layers after the first are elementary by the annihilator argument in the [layer count](binary_kernel_presentation.md).

The counted source pairs at the first transition are at most
\[
 F=\sum_{i=1}^s \bigl(r-\max(0,i-2,\tbinom{i-1}{2}-\tbinom s2+r)\bigr).
\]
For later transitions use $F=sx$. At a transition with next size $y$, the number of designated commutators is $y$ when all layers are elementary, and at least one otherwise. Call this lower bound $e$. These positions fix their entire tails. The positive-excess cost is therefore at most $(F-e)(R-y)$, where $R$ is the remaining log size. For the graded map use the smaller of $sb(k+y-b+1)$ and $(sk-e)y$, where $k=r$ at the first transition and can be replaced by the upper bound $x$ later. The breadth saving is $\binom{d-s}{2}b$, with $\lceil y/s\rceil\le b\le\min(x,y)$. The full depth maximum enumerates these values without a rank-one adjoint restriction. Its feasibility conditions are consequences of generation by the core and the designation of the $e$ commutators. The coarser breadth upper bound exact_x2 and its endpoint pruning are the ones in the [finite kernel calculation](assets/middle_solvable_shells.md). The total count can use the smaller of the coarse and depth bounds.

The allowance for first-layer relative orders is at most the smaller of $d+\delta-1$ and $\delta\lceil\log_2(d+\delta)\rceil$ bits by compositions or listing locations of repeated units. The analogous second-layer allowance uses $v-r\le\binom\delta2$. Record positive Sims-flag increments and the within-block pivot indices by at most $\min(r-1,(s-2)\lceil\log_2r\rceil)$ and $r\lceil\log_2(s-1)\rceil$ bits. For positive higher size $t$, record its layer cuts and positive relative-order exponents in $2t-2$ bits, the breadths in $t$ bits, and the defining pairs in $t\lceil\log_2(s\max(t,r))\rceil$ bits. Seven coordinates bounded by $n$ and four constant bits cover the remaining profile and the two multiplicity dimensions. Thus a maximum of the resulting exponents bounds the sum over profiles; this is the metadata function. Adding one bit to the larger of this estimate and $n$ includes abelian types. The elementary rank estimate caps the whole count.

For the multiplicity-only saving set $z_0=(d-s-\delta)_+$. The argument in the [layer count](binary_kernel_presentation.md) sums over the dimensions $z,k$, already allowed for in metadata. For given $z,k$, the Gaussian estimates give the saving at least $z^2-k(z+d-sr-k)-4$. Using $z\ge z_0$, $z\le d-s$ and the real quadratic maximum in $k$ gives the implemented saving up to the four bits already allowed. It is nondecreasing with $r$. The fixed-$t$ raw upper decreases with $r$ even before this saving. These facts, together with coarse_tail and monotonic bounds on the allowances, justify the prune and break tests inherited from the finite kernel calculation.

## Optional leading-map restriction

Let $L=\binom d2$. Every normalized leading map is determined by its $r$-dimensional dual image. For the fixed pivot set there are at most $2^{r(L-r)}$ possibilities. The incidence calculation in the [layer count](binary_kernel_presentation.md) bounds how many low-rank forms a qualifying image must contain. If that count is $c$ out of $A$ available ambient low-rank forms, then at length $i$ it gives at least $c+1-2^i$ choices of the next member of an independent tuple. Thus each usable tuple length $k$ bounds the number of images by
\[
 \frac{A^k\, 4\cdot 2^{(r-k)(L-r)}}{\prod_{i=0}^{k-1}(c+1-2^i)} .
\]
The numerator allows every ordered ambient tuple, and the completion factor bounds the Gaussian coefficient $\binom{L-k}{r-k}_2$. The fast generator rounds $\log_2 A$ upwards on a 1/64-bit grid using its top 24 bits rounded upwards and an integer 64th power. Each denominator logarithm is rounded down to an integer. Taking the minimum over all admissible ranks and thresholds gives a rigorously rounded exponent. The sentinel for an impossible map is applied only to a profile containing no groups.

At the first breadth $b$, the raw array weight receives the correction $\min(0,\log_2 M-r(L-r)+\binom{d-s}{2}b)$, where $M$ is the map upper bound. This is the conditional map comparison from the [layer count](binary_kernel_presentation.md). To combine it with the adapted-basis multiplicity, set $z=z_0$. For each $q\le z$ the $q$ trailing basis vectors in the centralizer save $srq$ bits; the full map bound is valid in this stratum too. Use the smaller of those two array counts and divide by $|\mathrm{GL}(z-q,2)|\ge 2^{(z-q)^2-2}$. The maximum plus $\lceil\log_2(z+1)\rceil$ bits bounds the sum over $q$. This gives the second multiplicity calculation in the native generator.

The integers in the native calculation fit 32-bit signed storage on $19\le n\le98$. The coarse pruning product uses 64 bits. The map incidence calculation uses arbitrary-precision integers.

Run the following commands from `blueprint/`. The first four compile the native program, generate the three bundled tables and compare each stream of rows with its table. The last compares the screen output with `mixed_order_comparisons.log`. The three tables are the [incidence bounds](mixed_map_fast.tsv), [native rank ceilings](mixed_rank_ceilings.tsv), and [supplementary rank bounds](mixed_rank_bounds.tsv). The native program reads the bundled incidence bounds and uses the unrestricted normalized-map bound for missing entries. [`mixed_screens.py`](mixed_screens.py) reads the native and supplementary rank tables in its default mode.

~~~sh
python3 -B mixed_incidence_fast.py 4 85 | diff - mixed_map_fast.tsv
c++ -std=c++17 -O3 -Werror mixed_rank_generator.cpp -o ./erdos1160-mixed-ranks
./erdos1160-mixed-ranks 19 98 mixed_map_fast.tsv | diff - mixed_rank_ceilings.tsv
python3 -B mixed_ranks_direct.py | diff - mixed_rank_bounds.tsv
python3 -B mixed_screens.py | diff -u mixed_order_comparisons.log -
~~~

The completed files contain 44,937 distinct improved incidence cells, 4,680 native kernel rank rows, and 187 supplementary low-rank rows. A supplementary row `n d U` bounds the number of groups of order $2^n$ and Frattini rank $d$ by $2^U$. Its exponent is in whole bits, while the native rows use quarter-bits. The supplement runs the rank loop of the [layer recurrence](layer_count.py) at ranks 4 through 14 for $25\le n\le41$. That loop takes the elementary rank bound when it is already below the comparison share, which happens in 21 rows, and keeps a coarser profile bound when it is below the profile budget. The tuple-count derivation applies to the full file.
