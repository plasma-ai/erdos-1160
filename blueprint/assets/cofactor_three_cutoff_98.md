# All cofactor-three groups from comparison exponent 98

For every integer $m\ge98$, the total number of groups of order
below $2^m$ with odd part three is less than $g(2^m)/8$. The proof
uses the kernel and rank split in the [cutoff at 320](cofactor_three_cutoff_320.md).
The [combined computation](cofactor_three_cutoff_98.py) checks the new
finite profile comparisons and the lower-kernel total.

## Kernel exponents at least 95

In the normal Sylow cases the kernel $P$ is a Sylow 2-subgroup, and
in the neither-normal case it is the kernel of the action on the
three Sylow 2-subgroups. Use $n=\log_2|P|$ and write $d$ for its
Frattini rank. The two relevant target exponents are $n+2$ and $n+3$,
respectively. Let $J(k)=2k^3/27-4k^2/9+2k/9-2$ be the Higman lower
exponent.

For $95\le n\le264$ and $d\le5n/8$, the
[strictly nonsaturated profiles](low_rank_strict_finite.md) and the
[saturated and binary-endpoint profiles](cofactor_three_low_saturated_depth.md)
both leave a deficit of more than $n$ below the Higman exponent
at their respective target. For strict nonsaturation at higher
ranks, the [high-rank finite estimate](strict_high_finite.md) gives
the same comparisons for $96\le n\le264$. At $n=95$ its two
contributions cost at most $2^{-50}$ times the respective target.
The [ordinary map tail](cofactor_three_all_ordinary.md) and the
[low-rank saturated tail](low_rank_saturated.md) handle larger $n$.

For the remaining neither-normal saturated and binary-endpoint
counts, use the [intermediate computation](s3_intermediate_finite.md)
through $n=528$ and the [class-two](s3_class_two_intermediate.md)
and [positive-depth](s3_deeper_intermediate.md) bounds for larger
$n$. The [higher-rank bridge computation](s3_high_rank_bridge_95.cpp)
applies the [bridge comparison](s3_high_rank_bridge.md) from
$n=95$. This checks the rank rows with $100d>67n$ and $3d<2n+5$.
The rows can only occur for $n<500$. Abelian kernels also give the
$n$-bit deficits using the partition bound $2^n$ and the two
fixed-kernel weights.

The geometric terms therefore cost at most
$9\cdot2^{1-95}+2\cdot2^{-50}$ times $g(2^m)$. The high-rank
neither-normal relative bound costs at most $4/63$ of $g(2^m)$.
In the normal case with $d>5n/8$, the relative comparison has
minimum rank at least 60. Its three fractions are bounded by
$2^{-2d_0/5+61/4}/(1-2^{-9/5})$,
$2^{-4d_0/5+45/4}/(1-2^{-4/5})$, and $61\cdot2^{7-60}$.
Each is below $1/128$, so their sum is below $1/32$.

## Smaller kernels

For $19\le n\le94$, the [finite kernel table](unweighted_finite_kernels.tsv)
gives logarithmic upper bounds in quarter-bits. For all $n$ the
[equivalent rank count](odd_order_comparison.md#a-bound-by-frattini-rank-for-prime-powers)
gives $(n+1)2^{n^3/8}$. Take the better available bound at each
$n$, and add $n^2/2+13$ for the action weight. The rounded-up
maximum of the resulting exponents for $0\le n\le94$ is 64296.
There are at most 190 terms after including both Sylow cases, so
64304 bounds the logarithm of their total. Its gap below $J(98)$
is $31462/27>6$, giving a cumulative fraction below $1/64$ for
all $m\ge98$. The total fraction is less than $1/8$.

The computation uses integer and rational arithmetic, the adjacent
C++17 sources, the unweighted kernel table and the uniform cofactor-three
bounds. Run [`python3 -B cofactor_three_cutoff_98.py`](cofactor_three_cutoff_98.py)
from the directory containing this file.
