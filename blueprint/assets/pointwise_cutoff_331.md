# The pointwise group-count comparison from exponent 331

For every integer $m\ge331$ and every positive integer $q<2^m$,
the estimates below give $g(q)<g(2^m)$. Here $g(q)$ counts
group isomorphism classes of order $q$. This is the pointwise
comparison in [Erdős Problem 1160](https://www.erdosproblems.com/1160).

## Orders with nontrivial odd part

Write $q=2^a b$ with $b$ odd. The following five families cover
every such order with $b>1$. Each fraction bounds the total in
the indicated family over all orders below $2^m$ whenever $m$ is at least the cutoff in that row.

| Odd parts and solvability | Cutoff used | Upper fraction of $g(2^m)$ | Proof |
| --- | ---: | ---: | --- |
| $b=3$, all groups | 320 | $1/8$ | [Cofactor three](cofactor_three_cutoff_320.md) |
| $b\in\{5,7,11,13\}$, all groups | 331 | $1/8$ | [Prime odd cofactors](prime_cofactor_uniform_331.md), which also allows larger primes |
| $b\in\{9,15\}$, solvable groups | 99 | $1/8$ | [Joint comparison](../tail_nine_fifteen.md) |
| $b=15$, nonsolvable groups | 99 | $1/4$ | [Joint comparison](../tail_nine_fifteen.md) |
| $b\ge17$, all groups | 328 | $1/4$ | [All larger odd parts](all_groups_odd_part_at_least_seventeen.md) |

The [joint check](joint_nine_fifteen.py) gives a total fraction below $1/256$ for rows three and four together, hence each row satisfies its own allowance. All groups of odd part nine are solvable by Burnside's two-prime theorem. Counting the joint estimate once gives the fraction $1/8+1/8+1/256+1/4=129/256$ in the paper. The fourth input to the Lean reduction uses the five separate allowances in the table. These give
$$\sum_{q<2^m,\ b(q)>1}g(q)
< (1/8+1/8+1/8+1/4+1/4)g(2^m)=\tfrac78g(2^m).$$
In particular the count at each of those orders is strictly
less than $g(2^m)$.

## Smaller powers of two

For $q=2^r$ with $0\le r<m$, the map on isomorphism classes
given by direct product with $C_2^{m-r}$ is injective by
cancellation. Its image excludes $C_{2^m}$ because $m\ge2$.
Thus $g(2^r)<g(2^m)$ as well. The remaining order $q=2^m$
gives equality.

## Scope of the comparison

The sum above concerns the orders with nontrivial odd part. The
smaller powers of two are compared individually. The
[finite comparison](pointwise_middle_102.md) covers $102\le m\le330$.

The combined computation runs the rank and exponent comparisons with integer and rational arithmetic. It compiles the [finite low-rank verifier](low_rank_saturated_finite.cpp) and the [intermediate $S_3$ verifier](s3_intermediate_finite.cpp) with C++17. It also runs the separate solvable and nonsolvable checks for odd parts nine and fifteen. The final checks use the joint estimate for those two rows and compare the totals with both bounds. Run [`python3 -B assets/pointwise_cutoff_331.py | diff -u pointwise_cutoff_331.log -`](pointwise_cutoff_331.py) from `blueprint/`. [Recorded output](../pointwise_cutoff_331.log)
