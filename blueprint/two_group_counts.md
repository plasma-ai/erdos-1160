# The explicit 2-group count bounds

The comparisons from $m=28$ to $m=330$ use explicit upper bounds on $g(2^n)$, the number of groups of order $2^n$. The ordinary table covers $19\le n\le336$. The reduction states the Li and Qiao inputs and four further steps with their proofs, then gives the exact inequalities that the table generators evaluate.

"LQ" cites [Li and Qiao, arXiv:2610.14509v3](https://arxiv.org/html/2610.14509v3).

## Notation

Let $P$ be a nonabelian group of order $2^n$. The proof records these profile coordinates.

| Symbol | Meaning |
| --- | --- |
| $d$ | Frattini rank, $\dim P/\Phi(P)$ |
| $s$ | Sims rank (size of the Sims core), $2\le s\le d$ |
| $u$ | $\log_2\lvert\gamma_2(P)\rvert$ |
| $t$ | $\log_2\lvert\gamma_3(P)\rvert$ |
| $v$ | $u-t$, the logarithmic size of $\gamma_2/\gamma_3$ |
| $r$ | rank of $\gamma_2/\gamma_3$, with $s-1\le r\le\binom s2$ and $r\le v$ |
| $\delta$ | $n-d-u$ |
| $e$ | $v-r$, the second-layer defect |
| $B$, $b_i$ | total breadth and the breadth at weight $i$ |
| $L$ | $\binom d2$, the dimension of alternating forms on $\mathbb F_2^d$ |
| $\ell$ | $su-\binom{d-s}2$ |

The programs work in quarter-bits: a value $U$ means the bound $2^{U/4}$.

## Named inputs from Li and Qiao

Each item is an input to the reduction.

- **LQ1 (Lemma 6.1).** $0\le e\le\binom{\delta}{2}$.
- **LQ2 (Theorem 6.3, equations (86) and (87), power words).** For one fully specified Sims record and one breadth sequence, equation (87) bounds the joint array count. Applying the layer-by-layer power estimate (47) and dropping the nonpositive $\Delta_2$ from (86) gives the [fixed-data exponent](finite_binary_tables.md#fixed-presentation-data)
  $$E\le\tfrac12(d^2u+du)-r^2-e+\tbinom t2+(d-1)\delta+X.$$
  The first two power-word contributions are at most $du+(d-1)\delta$ and $rt+(r-1)e$, each deeper one at most $s_im_{i+1}+\binom{s_i}2$, and the alternating term contributes $(\binom d2-r)u$. The [profile allowance](#the-profile-allowance) accounts for the other choices.
- **LQ3 (Lemma 6.2, equations (78) and (80), breadth).** Equation (78) gives $X=0$ when $t=0$. For $t>0$, the [coarse breadth estimate](finite_binary_tables.md#covering-the-layers-and-the-recorded-choices) sharpens the pair-product bound in Lemma 6.2. With $C=(u^2-v^2-3t-2v+2)/2$, it gives
  $$X\le s\min\bigl(C,\ su(B-1)\bigr)+\ell B,\qquad \lceil t/s\rceil\le B\le t.$$
- **LQ4 (Propositions 13.1 and 13.2, Remark 6.4, multiplicity).** Proposition 13.1 applies to every nonabelian group. Remark 6.4 permits the $s(\dim K)r$ independent affine constraints of Proposition 13.2 in the breadth-based array count. The [local multiplicity estimate](tail_presentation.md#application-to-the-effective-tail) combines these with LQ2 and LQ3 to give the saving
  $$D=\Bigl(\max(0,d-s-\delta)^2-\tfrac14\max(0,2d-s-sr)^2\Bigr)_+$$
  in the exponent, with an additive constant below 4 bits since $\pi_\infty(2)>1/4$.
- **LQ5 (Proposition 2.4 and §2.3, selected weight-two relations).** The selected indices in Proposition 2.4 and §2.3 give exactly $\sum_{k=1}^{s}(r-d_{k-1})$ relations at the first depth transition for a fixed flag, where $d_i$ is the mod-two bracket-span dimension in the first $i$ core generators and $d_0=0$. Li and Qiao use the coarser $sr_2$ in the bound in Proposition 5.10. The [positive-excess count](binary_kernel_presentation.md#costs-of-the-commutators) uses the selected list in that conditional argument after fixing the graded bracket and earlier excesses. The [flag estimate](binary_leading_map_bounds.md#use-in-the-two-routines) gives the upper bound
  $$\Sigma(s,r)=\sum_{k=1}^{s}\Bigl(r-\max\bigl(0,\ k-2,\ \tbinom{k-1}2-\tbinom s2+r\bigr)\Bigr).$$
- **LQ6 (equations (51), (55) and (78), depth transitions).** The [depth recursion](finite_binary_tables.md#covering-the-layers-and-the-recorded-choices) applies (55) and (78) one transition at a time. At a deeper stage with current layer size $x$, later total $R$, next size $y$ and breadth $b$, with $1\le y\le\min(R,sx)$ and $\lceil y/s\rceil\le b\le\min(x,y)$ by the breadth bounds in §4, the cost of the transition is at most
  $$sx(R-y)+b\bigl(s(x+y-b+1)-\tbinom{d-s}2\bigr).$$
- **LQ7 (Lemma 2.7(i), Proposition 4.3, Remark 4.4 and equation (54)).** The [normalized Gaussian count](binary_leading_map_bounds.md#normalization-and-incidence) gives a cost of at most $r(L-r)+2$ bits and supplies the leading-map term in the conditional argument of equation (54). The defining wedges are fixed, and their images are the target basis. At $d=4$, $L=6$ and $r=2$, the unnormalized count is $63\cdot62=3906$ surjections, exceeding $2^{10}$. The outside-pair saving $\binom{d-s}2 b_2$ in Proposition 4.3 applies to the conditional count of the full $L_2$-valued brackets. Equation (54) takes the minimum of that conditional count and the map-plus-lifts count.
- **LQ8 (Lemmas 8.2 and 2.7(ii), fixed-width maps).** The [binary incidence argument](binary_leading_map_bounds.md#ordinary-map-count) gives the following choices. In the strictly nonsaturated case $r<\binom{s-1}2$, with $h_0=s-1$ and $\nu=\binom{h_0}2-r$, the dual image of the leading map contains at least $q$ independent forms of rank at most $2A$: $q=h_0-4,h_0-2,h_0-1$ with $A=h_0-2$ for $\nu=1,2,3$, and $q=h_0-1$ with the least $A\ge1$ such that $(A+1)(2h_0-A-2)/2\ge r+4$ for $\nu\ge4$. Each such form has at most $2^M$ possibilities, $M=L$ if $A>d/2$ and $M=\min(L,A(2d-2A-1)+5)$ otherwise. Step C2 gives the choices of $q$ for $\nu\le3$, and step C4 gives the five bits in $M$.
- **LQ9 (§2.3, homogeneous recovery).** Once the leading bracket $L_1\times C_{\rm core}\to L_2$ is fixed, the leading values of the selected $L_2\times C_{\rm core}$ brackets determine the whole core bracket of that weight. Lemma 5.7 gives the positive-excess version.
- **LQ10 (Theorem 3.1, Proposition 2.5, equation (81), Proposition 2.4).** The [same-layer power estimate](fixed_rank_tables.md#the-defining-commutator-refinement) from equation (47) saves at least $\binom x2-\lfloor(x-1)^2/4\rfloor$, or $\binom x2$ when the layers are elementary. The total cost of the Sims record and core breadth sequence is at most $(2n+2)\log_2 n+4n-1$ bits. The proof of Proposition 2.5 gives the Sims-record cost, and equation (81) gives the sequence allowance. Proposition 2.4 gives presentation determinacy.

The programs also rely on four steps that go beyond the statements in Li and Qiao. Each is proved in the notes linked with it.

- **C1.** The savings of Remark 6.4 and Proposition 5.10 survive the breadth and depth refinements (used in LQ4 and LQ5 together with LQ6). The affine constraints of Proposition 13.2 fix leading core-to-outside residues, the breadth restrictions confine outside-to-outside values to cosets of adjoint kernels, and the selected-row reduction counts higher coefficients only after the graded bracket is fixed, so the savings apply to disjoint coordinates. [Presentation bounds](tail_presentation.md) · [Fixed-data estimates](assets/low_rank_saturated.md#fixed-data-estimates) · [Exact finite bound](assets/middle_solvable_shells.md) · [Fixed presentation data](finite_binary_tables.md#fixed-presentation-data) · [Defining-commutator refinement](fixed_rank_tables.md#the-defining-commutator-refinement) · [Selected leading brackets](assets/cumulative_dyadic_49.md#selected-leading-brackets) · [Squares and joint counts](assets/elementary_layer_refinements.md#squares-into-adjacent-layers)
- **C2.** For the dimension gaps $\nu=\binom{h_0}2-r=1,2,3$, the rank cutoff $2(h_0-2)$ gives at least $q=h_0-4,h_0-2,h_0-1$ independent forms, respectively. The binary incidence argument derives these cutoffs and the cutoff for $\nu\ge4$ in LQ8 explicitly. Li and Qiao's Proposition 9.2 gives the coarser $h_0-O(1)$ guarantee using an unspecified absolute constant in the cutoff for larger gaps. The common exterior factor used by the adapted branch of the programs is a separate consequence of the hollowing arguments. [Binary leading-map bounds](binary_leading_map_bounds.md#ordinary-map-count) · [Fixed-width map bound](assets/low_rank_strict_nonsaturation.md#a-fixed-width-map-bound) · [Leading maps](assets/low_rank_strict_finite.md#leading-maps-and-lifted-relations) · [Hollowing spaces](assets/elementary_layer_refinements.md) · [Common-factor subspace](assets/strict_nonsaturation_star.md)
- **C3.** With $x=2^{h_0}$, a form of rank at least four vanishes on at most a fraction $24/x^2$ of the $h_0$-spaces in the fixed-width map count. [Fixed-width map bound](assets/low_rank_strict_nonsaturation.md#a-fixed-width-map-bound) · [Normalization and incidence](binary_leading_map_bounds.md#normalization-and-incidence) · [Application to the tail](tail_presentation.md#application-to-the-effective-tail)
- **C4.** The form counts derived from Lemma 2.7 in LQ8. Lemma 2.7(ii) and equation (43) give $2\pi_\infty(2)^{-2}\le2048/81<32$, which supplies the five bits in $M$. [Ordinary map count](binary_leading_map_bounds.md#ordinary-map-count) · [Exact alternating form counts](assets/strict_high_smaller.md#exact-alternating-form-counts)

## The profile allowance

Both programs [`unweighted_finite_kernels.cpp`](assets/unweighted_finite_kernels.cpp) and [`map_depth_finite_kernels.cpp`](assets/map_depth_finite_kernels.cpp) add, at each profile, the allowance (in bits)
$$
\begin{aligned}
\mathrm{meta}={}&\min\bigl(d+\delta-1,\ \delta\lceil\log_2(d+\delta)\rceil\bigr)
+\min\bigl(v-1,\ \min(v-r_{\min},\tbinom\delta2)\lceil\log_2 v\rceil\bigr)\\
&+\min\bigl(r_{\max}-1,\ (s-2)\lceil\log_2 r_{\max}\rceil\bigr)
+r_{\max}\lceil\log_2(s-1)\rceil\\
&+[t>0]\bigl(3t-2+t\lceil\log_2(s\max(t,r_{\max}))\rceil\bigr)
+7\lceil\log_2(n+1)\rceil+4,
\end{aligned}
$$
with $r_{\max}=\min(v,\binom s2)$. The terms count, in order: first-layer relative orders, second-layer relative orders, the positive increments of the Sims flag, the defining pairs, the deeper layer ranks with their defining pairs and breadth sequence, the seven profile coordinates, and the four-bit multiplicity constant. In [`adjacent_joint_metadata.cpp`](assets/adjacent_joint_metadata.cpp) the term $7\lceil\log_2(n+1)\rceil$ is replaced by $\lceil\log_2 P(n,d)\rceil$, where $P(n,d)$ counts $(u,s,t,r)$ tuples in the enumerated numerical ranges, each weighted by the $(\min(\delta,d-s)+1)(d-s+1)$ choices of multiplicity dimensions.

The justification is that the allowance bounds the logarithm of the number of profiles and recorded choices, so the maximum over profiles of the fixed-data exponent plus the allowance bounds the logarithm of the sum over profiles.

## The inequalities evaluated by `unweighted_finite_kernels.cpp`

For each $n$ with $19\le n\le336$, [the program](assets/unweighted_finite_kernels.cpp) outputs $U(n)$ in quarter-bits and claims $g(2^n)\le2^{U(n)/4}$. It computes $U(n)=4+\max(U_0,\ \max_{\rm profiles}U_{\rm prof})$ with $U_0=4(n+\lceil\log_2(n+1)\rceil)$ for the abelian groups and the elementary-rank slot. The final $+4$ is the one bit that adds the fixed-data and elementary subfamilies. For a profile $(d,u,t,s,r)$ with $u=n-d-\delta$:

1. The raw bound is
   $$U_{\rm raw}=2\bigl(d^2u+du+2(d-1)\delta+t(t-1)+X_2-2r^2-2(v-r)\bigr)-4D+4\,\mathrm{meta}$$
   in quarter-bits, where $X_2=\max_B\bigl(s\min(2C,2su(B-1))+2\ell B\bigr)$ over $B\in\{\lceil t/s\rceil,\ t,\ \text{the two clipped integers at }1+\lfloor 2C/(2su)\rfloor\}$. This is LQ1 to LQ4 with $r$ ranging over $\max(s-1,v-\binom\delta2)\le r\le\min(\binom s2,v)$.
2. The elementary bound is $2nd(n-d)+4\lceil\log_2(n+1)\rceil$, which is $\tfrac12 nd(n-d)$ bits for the rank-$d$ groups.
3. When $r<\binom{s-1}2$, the map bound is $4\bigl((r-q)(L-r)+qM+2+Lw+\Sigma(s,r)w\bigr)+2sw^2+2(n^2-d^2)+4\,\mathrm{meta}$ with $w=n-d-r$, from LQ5 and LQ8. For $n\le140$ the program replaces $(r-q)(L-r)+qM$ by the smaller of it and $r(L-r)$.
4. For $n\le140$ and $t>0$, the depth bound replaces the breadth term by the exact optimum of the LQ6 recursion, with the first transition using $\Sigma(s,r)$ from LQ5 and $r$ in place of $x$ in the linear breadth coefficient.

The profile value is $U_{\rm prof}=\min(\text{raw},\ \text{elementary},\ \text{map},\ \text{depth})$, using each bound only where it applies. At fixed $(d,u,s)$ the search can skip whole depth intervals using either the coarse breadth estimate or a prefix maximum of the leading-map bound. At fixed depth the search can stop once the raw bound reaches the running maximum or falls below it, since the raw bound decreases with $r$. [Profile pruning rules](finite_binary_tables.md#why-the-search-can-skip-profiles)

## Further table generators

- **[`map_depth_finite_kernels.cpp`](assets/map_depth_finite_kernels.cpp), $19\le n\le140$.** Adds the alternative leading-map counts $N_2$ of the strict finite proof, with $h=s-1$: the codimension cases $1\le\nu\le3$, the common exterior factor when $2h-r\ge13$, the rank-two tuple count $d^2+(r-h)(L-r)+2$ when $s=d$, and the exponent $d$ when also $r=d-1$ and $d\ge8$. It adds $\min(0,\ N_2-r(L-r)+\binom{d-s}2b_2)$ to the first transition (or $\min(0,N_2-r(L-r))$ at $t=0$) and takes the minimum of this branch, without the saving $D$, and the depth branch with $D$.
- **[`adjacent_joint_metadata.cpp`](assets/adjacent_joint_metadata.cpp), $47\le n\le67$.** Bounds each Frattini rank separately. The [cumulative comparison](assets/cumulative_dyadic_49.py) sums the rank bounds. The transition cost becomes
  $$(F_i-e)(R-y)+\min\bigl\{sb(x+y-b+1),(F_i-e)y\bigr\}+c(y)-\tbinom{d-s}2b-p(x)-[\text{sq}]\,xy,$$
  where $e=y$ for $\delta\le1$ and $e=1$ otherwise, $F_i=sx$ at the deeper transitions $i\ge3$, $c(y)$ is the exact $\lceil\log_2\binom{N}{k}\rceil$ cost of choosing the defining pairs among $N=F_i$ positions ($k=\min(y,N-y)$ for elementary layers and $k=\min(y,\lfloor N/2\rfloor)$ otherwise), and $p(x)$ is the LQ10 power saving (deducted only at $i\ge3$, since the powers at the first transition [are already counted](fixed_rank_tables.md#the-defining-commutator-refinement)). In the square branch at $\delta=0$, the [adjacent square saving](assets/elementary_layer_refinements.md#squares-into-adjacent-layers) applies and the Gaussian bound caps the joint cost $\min\{sb(x+y-b+1),(F_i-e)y\}+c(y)$ at $(F_i-e)y+2$. The first transition uses $F_2=\Sigma(s,r)$ from LQ5 for both the positions and the cap, with $r$ in place of $x$ in the breadth coefficient and the square term. When $\delta\le1$ the program sums the contributions over layer sizes and breadths. It rounds small contributions up on a 28-bit grid and takes a whole-bit ceiling at each recursive state, so the result is an upper bound for the sum. It uses LQ9 for the selected leading brackets and the profile allowance $\lceil\log_2P(n,d)\rceil$ above. At $\delta=0$ the adapted branch sets $h=s-1$ and uses the common-factor subspace at the threshold $2h-r\ge10$ (8 when $d=s$ and 9 when $d=s+1$ or $s+2$). It replaces the flag and defining-pair allowance and, when also $d=s$ and $r=h$, can deduct a further first-layer square cost. [Full transition and adapted-basis derivation](assets/cumulative_dyadic_49.md#selected-leading-brackets)
- **[`ordinary_depth_defined_rank_bounds.cpp`](assets/ordinary_depth_defined_rank_bounds.cpp).** Its stored table covers $19\le n\le63$, and the cumulative comparison uses this generator for $68\le n\le91$. It uses the same per-rank computation without the per-transition defining-pair cost $c(y)$, the adjacent square saving and the summed bound (the profile allowance still contains its coarse defining-pair term): the transition is $(F_i-e)(R-y)+\min\{sb(x+y-b+1),(sx-e)y\}-\binom{d-s}2b-p(x)$, with $e=y$ for elementary layers and $e=1$ otherwise, $F_i=sx$ for $i\ge3$ and $F_2=\Sigma(s,r)$. At the first transition the cap is the coarser $(sr-e)y$, and $p(x)$ is not deducted there. When $\delta\le1$ all layers beyond the first are elementary.

## How the tables are used

The [solvable comparison](mixed_screens.py) uses the [ordinary table](assets/unweighted_finite_kernels.tsv), the [mixed rank ceilings](mixed_rank_ceilings.tsv) and the [supplementary ranks](mixed_rank_bounds.tsv). Its `--original` mode uses the [defining-commutator table](assets/ordinary_defined_ranks_19_63.tsv) and the [tower table](assets/equivariant_tower_rank_dp_20_98.tsv) in place of the mixed rank ceilings. The [nonsolvable comparison](nonsolvable_middle.py) uses the ordinary and defining-commutator tables. The [odd-part-three comparison](relative_three.py) uses the ordinary, [map-depth](assets/unweighted_map_depth_finite_kernels.tsv) and defining-commutator tables and extends the last to $64\le n\le95$. The [large-odd-part solvable comparison](assets/solvable_large_middle_65.py) uses the ordinary and map-depth tables. [Tower generator](fixed_rank_tables.md#passing-to-a-fixed-rank) · [Mixed-rank generator](mixed_order_rank_counts.md)

## Supplementary cumulative comparison

For the cumulative count of smaller powers of two, [`cumulative_dyadic_49.py`](assets/cumulative_dyadic_49.py) takes, for each $n$, the minimum of the [ordinary table](assets/unweighted_finite_kernels.tsv), the [map-depth table](assets/unweighted_map_depth_finite_kernels.tsv) where available, and the per-rank sums for $47\le n\le91$. Call it $\bar U(n)$, in bits. Write $H(m)=J(m)$ for $m\ge55$. For $49\le m<55$, take the maximum of $J(m)$ and the integer floor of the base-two logarithm of the largest Higman ratio at $d=\lfloor2m/3\rfloor-2,\ldots,\lfloor2m/3\rfloor+2$. Here $J(m)=2m^3/27-4m^2/9+2m/9-2$. [Higman’s lower bound](proof.md#reductions) · [Construction and count](assets/order_4096.md#order-4096) · [Derivation of $J(m)$](base_and_odd.md#odd-orders-at-every-exponent)

For $49\le m\le330$ the comparison gives
$$\log_2\Bigl(2^{\bar U(m-1)}+2^{\bar U(m-2)+\lceil\log_2 m\rceil}\Bigr)<H(m)-6,$$
which, with monotonicity $g(2^a)\le g(2^{m-2})$ for $a\le m-2$, gives $\sum_{a<m}g(2^a)<g(2^m)/64$. From `assets/`, `python3 -B cumulative_dyadic_49.py` prints the least gap of $109/16$ bits at $m=49$, leaving $13/16$ bits beyond the required six. [Cumulative estimates](assets/cumulative_dyadic_49.md)
