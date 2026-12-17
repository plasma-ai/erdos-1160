# Solvable mixed-order groups from comparison exponent 110

For every integer $110\le m\le331$, the solvable groups of order
$2^a h<2^m$ with $a\ge1$ and odd $h\ge3$ number fewer than
$5g(2^m)/8$. The odd-part-three contribution is less than one eighth
by the [cofactor-three comparison](cofactor_three_cutoff_98.md).
The odd parts $5,7,9,11,13,15$ contribute less than one quarter,
and the odd parts at least $17$ contribute less than one quarter.
The [comparison from exponent 331](pointwise_cutoff_331.md)
continues the solvable bound pointwise for all larger exponents.

## Splitting by the Frattini rank of the kernel

Use the notation and the upper exponent $U(n)$ for $g(2^n)$ from the
[finite shell comparison](middle_solvable_shells.md). Here $U(0)=0$.
Put $a=\log_2|G|_2$ and let $b=\lceil\log_2 h\rceil$.
For each quotient $\Gamma=G/O_2(G)$ put $P=O_2(G)$, $|P|=2^n$,
$n=a-j$, and let $T$ be a Sylow $2$-subgroup of $\Gamma$ of order
$2^j$. Write $d=d(P)$. The [odd quotient estimate](solvable_moderate_odd_part.md#counting-groups-above-one-sylow-2-subgroup)
gives $j\le8b/5$. For fixed $\Gamma$ and $d$, the log count
over all possible kernels is at most

$$
E_S=U(a)+ja+(n+b)d .
$$

Indeed, fix the isomorphism type of a Sylow $2$-subgroup $S$ of $G$.
Specify the projection from $S$ to $T$ by the images of at most $a$
generators. This fixes the kernel and the marked restriction.
There are at most $2^{(n+b)d}$ actual actions of an odd Hall
subgroup $H$ of $\Gamma$ on $P$, by the
[fixed Sylow extension argument](middle_solvable_shells.md#shell-arithmetic).
The outer action is determined by the restrictions to $H$ and $T$,
and odd-index restriction is injective on the extension classes
for this outer action.

Alternatively, fix the isomorphism type of $P$. Choose an actual
action of $H$ in at most $2^{(n+b)d}$ ways as before. For each
of $j$ polycyclic generators of $T$, choose the automorphism
of $P$ induced by any lift. This costs at most $2^{jnd}$, since
an automorphism of $P$ is determined by its values on $d$ generators.
These choices determine the outer action of $\Gamma$. Restriction
in $H^2(\Gamma,Z(P))$ is injective. A polycyclic presentation
of $T$ on $j$ generators has at most $j(j+1)/2$ relators, so
$H^2(T,Z(P))$ has at most $|Z(P)|^{j(j+1)/2}$ classes, by recording
the relator values on lifts with the action fixed. Each valid
record gives a presentation onto the extension of order at most
the product of the two group orders. Consequently a second upper
exponent is

$$
E_P=\min\{U(n),nd(n-d)/2\}+(n(j+1)+b)d+nj(j+1)/2.
$$

This bound penalizes kernels of large rank via the elementary
rank-specific bound in the minimum. Both estimates apply to the
same fixed kernel rank, so the computation uses $\min(E_S,E_P)$ and
sums over ranks $0\le d\le n$. It multiplies by the bound on
$S(2^j h)$ from the [solvable group theorem](solvable_large_odd_part.md),
sums over $j$, and retains the better of this count and the
original shell estimate for each $(a,b)$. The computation uses the
new bound when $b\le14$.

The exact shell size is $2^{b-2}$ for $b\ge2$. The
[integer sum computation](middle_solvable_rank_split.py) multiplies
by this size before summing the counts for all shells with
$a+b\le m$. All exponents are rounded upwards on the grid
$\frac1{16}\mathbb Z$. For each residue $r$ modulo 16, the scaled
numerator for $2^{r/16}$ is rounded up on the grid $\frac1{2^{32}}\mathbb Z$
by integer sixteenth powers. To sum powers of two, divide them
by the largest upper power, use these mantissas and directed
rounding, and take an integer sixteenth power to recover an
upper bound on the log sum. The bounds for $a\le2$ and
$26\le m\le34$ are those from the
[finite shell comparison](middle_solvable_shells.md#small-even-exponents-for-26le-mle34),
applied to all the odd parts for these two values of $a$.

The resulting cumulative upper bounds are below $g(2^m)/4$
on these intervals.

| Exponents $m$ | Odd parts $h$ |
| --- | --- |
| 26 through 331 | $h>2048$ |
| 46 through 331 | $h>1024$ |
| 49 through 331 | $h>512$ |
| 52 through 331 | $h>256$ |
| 61 through 331 | $h>128$ |
| 76 through 331 | $h>64$ |
| 92 through 331 | $h>32$ |
| 110 through 331 | $h>16$ |

## Odd parts five, seven, nine, eleven, thirteen and fifteen

For prime odd parts $q=5,7,11,13$, the
[prime extension argument](prime_cofactor_uniform_331.md#extension-weights-for-a-fixed-kernel)
classifies the both-nonnormal quotients as $C_q\rtimes C_{2^j}$,
with $1\le j\le v_2(q-1)$. The opposite Sylow positions are
split and treated together. In those cases the Sylow $q$-order of
$\operatorname{GL}(d,2)$ is at most $2^{2d}$ for each prime, and
$|\operatorname{Aut}(C_q)|_2\le4$. The combined multiplier over
a fixed Sylow $2$-group is therefore at most $2^{2n+1}$,
where $n$ is its order exponent.

For the neither-normal cases, take $P=O_2(G)$, $|P|=2^n$,
let $d=d(P)$ and $w=n-d$, and fix the order-$q$ action by
normalizing it into a Sylow $q$-subgroup of $\operatorname{Aut}(P)$.
This costs at most $2^d$ choices for $q=5,11,13$, by
$v_q(2^f-1)=1$ at $f=\operatorname{ord}_q(2)=4,10,12$ respectively
and $v_q|\operatorname{GL}(d,2)|\le dq/[f(q-1)]$.
At seven it costs at most $2^{7d/6}$ by $f=3$ and $7<8$.
The fixed block of the order-$q$ action has dimension $f_0$.
For $q=5,11,13$ the moving block has dimension $fs$ for one
irreducible type with multiplicity $s$. The linear action of
the $2^j$-generator on it has at most
$4\cdot2^{(1-2^{-j})f s^2}$ choices by finite-field descent.
At seven use the [two exchanged cubic types](prime_odd_parts_m25.md),
both with the same multiplicity $s$. Since $j=1$, the moving
block gives at most $2^{3s^2}$ choices and has dimension $6s$.

For $j=1$, an involution with difference from the identity of rank
$k$ on the fixed block has at most $4\cdot2^{2k(f_0-k)}$ choices,
by choosing the image and kernel of its difference, and the
isomorphism of the corresponding rank-$k$ spaces. Its square
value has at most $2^{f_0-k}$ possibilities in the fixed block.
The sum over $k$ is at most $8\cdot2^{f_0(f_0+1)/2}$.
For even $f_0$, the normalized exponent at
$k=f_0/2+i$ is $-2i^2-i$, whose sum over all integers is below 2.
For odd $f_0$, use $k=(f_0-1)/2+i$, giving $-2i^2+i$, again
with sum below 2. In each case one tail is bounded by
$\sum_{i\ge1}2^{-(2i-1)}$ and the other by $\sum_{i\ge1}2^{-3i}$.

For $j=2$ the fixed block operator is $I+N$ with $N^4=0$.
With kernel flag increments $c_i$, the flags have at most
$4^3 2^{\sum_{i<j}c_i c_j}$ choices by Gaussian binomial bounds.
The choices for $N$ lowering this flag have at most
$2^{\sum_{i<j}c_i c_j}$ elements. There are at most
$(f_0+1)^3$ choices of the increments, and
$2\sum_{i<j}c_i c_j\le3f_0^2/4$. Allow $2^{f_0}$
for the image of the fourth power. The lifts of the indicated
automorphism and the relation value cost at most $2^{dw+w}$
in either case. Using $f_0^2+fs^2\le d^2$ when the moving
type is unique, and $f_0^2+6s^2\le d^2$ at seven, gives the
valid weights

$$
2^{n^2/2+2n+6}\quad (j=1),\qquad
2^{3n^2/4+2n+8+3\lceil\log_2(n+1)\rceil}\quad (j=2).
$$

Here $d^2/2+dw\le n^2/2$, $3d^2/4+dw\le3n^2/4$,
and the remaining linear cost at $j=1$, including the odd
action even at seven, is at most $f_0/2+w+7d/6\le2n$.
The shifts in the neither-normal cases are
$n+j+\lceil\log_2q\rceil\le m$. In the normal cases they are
$n+\lceil\log_2q\rceil\le m$. The integer computation checks all
these weights on their applicable ranges.

The [marked Sylow comparison for odd parts nine and fifteen](solvable_cofactors_9_15.md)
bounds their combined solvable count by $g(2^m)/32$ from $m=99$.

For each absolute prime case, the
[exact small-cofactor computation](small_cofactor_middle.py) takes
the maximal upper exponent over its kernel orders, allows
for summing those orders, and confirms a further gap of
six bits below the Higman exponent. The ten prime case
labels thus contribute less than $10g(2^m)/64$. Adding the
odd parts nine and fifteen leaves the total for
$h\in\{5,7,9,11,13,15\}$ below $g(2^m)/4$.
