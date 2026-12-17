# Solvable odd parts nine and fifteen at exponents 58 through 109

For $58\le m\le109$, fewer than $g(2^m)/32$ solvable groups of
order below $2^m$ have odd part nine or fifteen. Here $g(k)$ counts
isomorphism classes of groups of order $k$. The proof evaluates the
fixed-Sylow action exponent as a quadratic in the actual possible
kernel rank. It uses the [ordinary depth rank bound](ordinary_depth_defined_rank_bounds.md)
for the absolute comparison.

## Action counts

Let $G$ be a group in this family, $S$ a Sylow 2-subgroup of order
$2^a$ and rank $d$, and $P=O_2(G)$. Write $Q=G/P$ and let $T$ be its
Sylow 2-subgroup of order $2^j$ and rank $r$. The
[quotient and module classification](solvable_cofactors_9_15.md#the-quotient-and-its-modules)
gives at most 512 quotient types over both odd parts. It gives
$j\le4$, $r\le2$, and $\dim H^2(T,\mathbb F_2)\le r+1$.
For $r=1$, the cyclic group has $\dim H^2(T,\mathbb F_2)=1$.

When $j\ge1$, mark a projection $S\twoheadrightarrow T$ in at
most $2^{jd}$ ways, put $n=a-j$, and write $d_0=d(P)$. Let $u$
be the dimension of the coinvariants of $P/\Phi(P)$ as a
$T$-module. The five-term sequence gives
$$d-r\le u\le \min(n,d+\mathbf 1_{r=2}),\qquad u\le d_0\le n.$$
For each prescribed $T$-action, the classification gives at most
$(d_0+1)^8$ linear $Q$-module types. A second bound comes from
induction from $T$, of dimension $h d_0$ for $h\in\{9,15\}$.
Every nontrivial indecomposable has dimension at least two, so the
induced module has at most $\lfloor h d_0/2\rfloor$ nontrivial
summand positions. Choose at most $\lfloor d_0/2\rfloor$ positions,
padding with dummy positions. The number of trivial summands is
determined by dimension. This gives at most
$(\mathrm e(h+1))^{d_0/2}<2^{11d_0/4}$ types when $d_0>0$,
using $\mathrm e<11/4$ and $44^2<2^{11}$. For $d_0=0$ there is one type.

The linear actions of one type at the fixed $T$-restriction cost
at most $2^{u d_0}$ via the linear centralizer. The outer lifts
cost at most $2^{d_0(n-d_0)}$, and the fixed Sylow extension
determines at most one full extension for each outer action.
Thus the logarithm of the absolute multiplier at this profile
is at most
$$jd+d_0(u+n-d_0)+\min(11d_0/4,8\log_2(d_0+1)).$$
For the corresponding bound multiplied by $|A_S|$, where $A_S$
is the image of the automorphism group on $S/\Phi(S)$, add the
shear cost $(d-r)r$. The same projection-orbit argument applies
as in the [marked-Sylow estimate](solvable_cofactors_9_15.md#counting-above-a-fixed-sylow-2-subgroup).
The implementation substitutes the upper bound on $u$, iterates
over the integers $d-r\le d_0\le n$ and the possible $(j,r)$,
then adds nine bits to cover the quotient types.

When $j=0$, the group is a semidirect product of $S$ by $C_9$,
$C_3^2$, or $C_{15}$. The first two actions can be conjugated
into a fixed Sylow 3-subgroup of $\operatorname{Aut}(S)$ and
specified by at most two generator images. For $C_{15}$ first
choose the 3-part the same way, then choose the commuting 5-part
in a fixed Sylow 5-subgroup of its centralizer. The Frattini action
of $\operatorname{Aut}(S)$ has 2-group kernel, so the Sylow 3 and
5 sizes are at most $2^{6d/5}$ and $2^{3d/4}$ by the valuation
formula for $|\operatorname{GL}(d,2)|$. The latter formula uses
$\operatorname{ord}_3(2)=2$ and $\operatorname{ord}_5(2)=4$,
$v_3(2^2-1)=v_5(2^4-1)=1$, $3^5<2^8$, and $5^5<2^{12}$.
The combined action multiplier has exponent at most $12d/5+2$.
For the relative comparison include a further $d^2$ bits for $|A_S|$.

## Exact comparison

At fixed $(a,d)$ put $w=a-d$ and $D=d(d+1)/2$. Apply the
[central extension comparison](frattini_extension_comparison.md)
with four dimensions when $D\ge2w+4$. Its lower exponent before
dividing by $|A_S|$ is $4(D-2w-4)$. Whenever this exceeds the upper
relative source exponent by at least 18, charge the cell to
$2^{-18}g(2^{a+4})$. The computation tests this separately for $j=0$
and $j\ge1$. Every eligible source order satisfies $a+4\le m$.
For $0\le a\le105$ there are at most 6,056 relative cells.

For all other cells add the absolute action exponent to the
smaller of the elementary rank bound and the finite ordinary
depth bound. Sum the applicable cells on an upward-rounded
$1/16$-bit grid. For $58\le m\le109$, the absolute gap from the
Higman lower exponent is at least $250/27$ bits. This costs less
than $g(2^m)/128$. Since $6056\cdot2^{-18}+1/128<1/32$, the
relative and absolute terms prove the stated fraction. The
[exact computation](cofactors_9_15_repaired_finite.py) regenerates the
rank bounds and runs the comparisons.
