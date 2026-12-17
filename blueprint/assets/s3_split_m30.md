# Tracking movement on the derived subgroup through equivariant layers

The [whole-layer recurrence](s3_early_bridge.md#equivariant-whole-layers)
can distinguish whether the three-cycle fixes the derived subgroup
of the 2-kernel. The [fixed-derived count](s3_fixed_derived_m30.md)
handles the pointwise fixed case separately. The split count then
only has to bound groups with a moving factor in the lower central
layers.

Consider a quotient by a nontrivial normal abelian subgroup
$L\le Z(P)\cap P'$. Write $Q=P/L$. The order-three action fixes $P'$
pointwise if and only if it fixes both $L$ and $Q'$. Indeed, if it fixes
both, then $\alpha(x)=x\ell$ for each $x\in P'$ and some $\ell\in L$
fixed by $\alpha$. The identity $\alpha^3=1$ implies $\ell^3=1$.
Since $L$ is a 2-group this gives $\ell=1$. The reverse implication
uses $Q'=P'/L$. The action on an abelian layer $L$ is trivial if and
only if it is trivial on $L/2L$, since the automorphism kernel of this
reduction is a 2-group.

For each profile maintain bounds $(F,M)$ for the pointwise fixed and
moving cases. The multipliers $(U,V)$ for a layer separate its
module types into those with zero and positive moving multiplicity
on $L/2L$. For a fixed quotient and width, the resulting contributions
are $F U$ to the first bound and $F V+M(U+V)$ to the second. Sum these
products over the admissible widths and profiles. This works for
the whole final layer, and also for the two possible elementary
chief factors. Take the minimum of the resulting separate upper
bounds for each case. The elementary class-two estimate uses the
same split, according to whether its invariant quotient of the
quadratic module has zero or positive moving multiplicity.

An abelian seed lies entirely in the first bound. Its canonical
marked action is counted using cyclic-height flags as in the
whole-layer proof. The count can incorporate the first flag as
follows. Among the rank-$d$ cyclic factors of the abelian group,
let $t$ have order at least four. The image of its order-two
torsion in the Frattini quotient is an invariant subspace of
dimension $d-t$. Choose its fixed and moving subspaces with the
elementary invariant-subspace count. Bound the remaining flags
on the $t$-dimensional quotient by all flags of the prescribed
dimensions. This is the seed count in the
[split computation](s3_moving_frattini_m30.py).

The same recurrence also tracks movement on the Frattini subgroup
itself if the abelian seeds are split at that first flag. In that
case an abelian seed is fixed exactly when its flag of dimension
$d-t$ contains the entire moving subspace. This follows from
$2P\cong P/P[2]$ in the abelian seed and from the 2-group
automorphism kernel on its Frattini quotient. When tracking
movement on $P'$, use the sum of the two seed counts for $F$ and
put $M=0$.

The [integer driver](run_s3_split_exact.py) exports the admissible
profiles and cohomology ceilings to the
[GMP recurrence](s3_split_exact.cpp). Its derived mode uses the
second choice above, sums the moving counts at all ranks, and
adds the fixed-derived count once. The numerical comparison
multiplies by the Higman denominator and uses a strict inequality
on integers.

The [full comparisons](s3_split_exact.md) from $m=38$ through
$48$ each leave more than 17 bits below the Higman comparator.
The [preceding computation](s3_early_bridge.md) supplies the same
strict fraction $1/128$ at $30\le m\le37$. The
[rank-six pencil bound](s3_rank_six_pencil.md) lowers the
largest remaining rank-25 term at exponent 48.
