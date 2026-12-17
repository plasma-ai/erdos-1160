# Fixed-kernel weights when the three-cycle moves the derived subgroup

Let $P$ have rank $d$ and Frattini subgroup of order $2^w$.
In the neither-normal case at odd part three, write
$\alpha,\beta,y$ for the actions of an order-three lift and an
inverting transposition lift and the square of the latter lift.
These data determine the group over $P$, as in the
[fixed-kernel extension proof](s3_cofactor_three_weights.md).
Assume that $\alpha$ acts nontrivially on $P'$. Then it acts
nontrivially on $\Phi(P)$ as well. Let
$q=\log_2|\Phi(P):C_{\Phi(P)}(\alpha)|$. The $\alpha$-orbits
on the set $\Phi(P)$ have size one or three. Thus $2^q\equiv1
\pmod3$, and $q\ge2$.

Fix the linear action pair at moving multiplicity $a$ and
reflection rank $j$ on the fixed part, of dimension $f=d-2a$.
Choose lifts of the $f$ fixed generators in $C_P(\alpha)$ using
coprime fixed-point lifting. Two compatible action lifts of
the reflection differ by an automorphism acting trivially on
$P/\Phi(P)$ and commuting with $\alpha$. The images of the
chosen $f$ lifts therefore each have at most $2^{w-q}$ choices.
The other $a$ module generators each have at most $2^w$ choices,
as their images determine the images of their order-three
translates. The square $y$ has reduction in the common fixed
space of dimension $f-j$ and is fixed by $\alpha$. Thus it
contributes at most $2^{f-j+w-q}$ choices. Replacing $q$ by two
gives the bound

$$
2^{(f+a+1)w+f-j-2(f+1)}
$$

for the choices beyond the linear action pair. This sharpens
the standard marking allowance by $2(f+1)$ bits.

The [integer rank bound](s3_moving_kernel_weights_m30.py)
multiplies by the exact upper counts of linear reflection
choices at each $j$ and the
[moving-dimension counts](s3_sylow_cycle_weights.py) for the
order-three action. An action can be conjugated into a Sylow
3-subgroup of $\operatorname{Aut}(P)$. Its image injects into a
Sylow 3-subgroup of $\operatorname{GL}(d,2)$ because the
Frattini reduction kernel is a 2-group. This justifies counting
its possible elements with the prescribed moving dimension.

The final product uses the [pure rank count](ordinary_depth_defined_rank_bounds.md)
for $P$. For each rank one may take the minimum of this
bound and the split cohomology recurrence. A rank whose
product is already below its contribution budget can be
included directly.
