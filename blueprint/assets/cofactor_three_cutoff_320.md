# All cofactor-three groups from comparison exponent 320

For every integer $m\ge320$, the cumulative number of groups of
order below $2^m$ with odd part three is less than $g(2^m)/8$.
If either Sylow subgroup is normal, write $2^n$ for the order
of the Sylow 2-subgroup. Otherwise take $2^n$ to be the order
of the kernel of the action on the three Sylow 2-subgroups.

## The kernel exponents at least 265

For strictly nonsaturated kernels in the normal Sylow cases, use the [low-rank normal Sylow bound](../normal_sylow_tail.md) when $d\le n/2$ and the [higher-rank normal Sylow bound](cofactor_three_all_ordinary.md#interval-checks-and-summation) when $d>n/2$. The low-rank calculation has more than $n^2/3$ bits of slack in its bound of $2^{-n}g(2^{n+2})$. Thus each range contributes at most $2^{-n-1}g(2^{n+2})$. The [all-rank bound](cofactor_three_all_ordinary.md) gives at most $2^{-n}g(2^{n+3})$ in the neither-normal case.

For saturated and binary-endpoint kernels with $d\le5n/8$, the [low-rank count](low_rank_saturated.md) gives the unweighted bound $2^{2n^3/27-4n^2/9-1}$. The [normal action bound](order_three_sylow_action.md) $2^{n+1}$ and [neither-normal action bound](s3_cofactor_three_weights.md) $2^{d^2/2+d(n-d)+13}$ give a deficit of more than $n$ below $J(n+j)$, with $j=2$ and $3$ respectively, using $d^2/2+d(n-d)\le55n^2/128$ on these ranks. Here $J(k)=2k^3/27-4k^2/9+2k/9-2$ is the Higman lower exponent.

There are at most $2^n$ abelian kernels, indexed by partitions of $n$. For every rank $d$, $d^2/2+d(n-d)=n^2/2-(n-d)^2/2\le n^2/2$. The two action weights therefore leave a deficit of more than $n$ for abelian kernels of every rank from $n=265$.

For neither-normal saturated and binary-endpoint kernels with
$5n/8\le d\le67n/100$, use the
[finite intermediate count](s3_intermediate_finite.md)
through $n=528$ and the
[class-two](s3_class_two_intermediate.md) and
[positive-depth](s3_deeper_intermediate.md) bounds for
larger $n$. This costs at most $2\cdot2^{-n}g(2^{n+3})$
at each $n$. If $d>67n/100$ and $d<2(n-d)+5$, the
[exact bridge](s3_high_rank_bridge.md) gives another
$2^{-n}g(2^{n+3})$. These rank rows can only occur for
$n<500$, since $3d-2n>n/100$.

The two half-size contributions for strictly nonsaturated kernels in the normal Sylow cases count as one geometric term. There are nine geometric terms in total at each $n$. Using $n+j\le m$ when the corresponding mixed order occurs, their cumulative cost is at most $9\cdot2^{1-265}g(2^m)$. The [relative $S_3$ comparison](s3_cofactor_three_weights.md#relative-comparison-at-high-rank) bounds the remaining neither-normal ranks $d\ge2(n-d)+5$ by $g(2^m)/63$. The sum below allows $4g(2^m)/63$ for these ranks.

The remaining normal ranks $d>5n/8$ have $d\ge166$. The [relative normal comparison](relative_normal_cofactor_three.md) can start at $d_0=\max(166,\lceil5(n-d)/3\rceil)$ and gives less than $g(2^m)/32$. Its three fractions are bounded by $2^{-2d_0/5+61/4}/(1-2^{-9/5})$, $2^{-4d_0/5+45/4}/(1-2^{-4/5})$, and $167\cdot2^{7-166}$. Each is below $1/128$.

## The smaller kernel exponents

For $0\le n\le264$, there are at most $(n+1)2^{n^3/8}$
kernel types. Use the bound $2^{n^2/2+13}$ for either
extension weight. There are at most 265 exponents and two
Sylow cases, so the logarithm of the sum is at most
$$264^3/8+264^2/2+33=2334849,$$
using $2\cdot265^2<2^{20}$. This is below $J(320)-6$.
Monotonicity therefore puts the contribution under
$g(2^m)/64$ for all $m\ge320$.

The sum of these four fractions is less than $1/8$.
The [rational computation](cofactor_three_cutoff_320.py) checks
the comparison constants.
