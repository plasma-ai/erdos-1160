# The cumulative group-count comparison from exponent 331

Let \(g(a)\) count isomorphism classes of groups of order \(a\).
For every integer \(m\ge331\), the estimates below give
\[
\sum_{1\le a<2^m}g(a)<g(2^m).
\]
The [comparison for orders with nontrivial odd part](pointwise_cutoff_331.md)
bounds their total by \(7g(2^m)/8\). It remains to count the smaller
powers of two. Write
\[
Q(n)=\frac2{27}n^3-\frac49n^2,\qquad
J(n)=Q(n)+\frac{2n}{9}-2.
\]
The Higman construction gives \(g(2^n)\ge2^{J(n)}\). [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

## Strict nonsaturation

For \(n\ge330\), the strictly nonsaturated nonabelian groups of order
\(2^n\) contribute fewer than \(2^{J(n+1)-n}\) groups. The computation uses
the [recorded data and map bounds](low_rank_strict_nonsaturation.md)
and the [finer map and breadth bounds](cofactor_three_all_ordinary.md).
Set \(N=330\), \(x=d/n\), and
\[
A(x)=2/27-x^2(1-x)/2,\qquad
T=-2/9-13/(9N)-58/(27N^2).
\]
The target exponent is
\[
J(n+1)-n=\frac2{27}n^3-\frac29n^2-\frac{13}{9}n-\frac{58}{27}.
\]
Thus it suffices to compare, after subtracting the leading cubic
\(2n^3/27\) and dividing by \(n^2\), with the uniform lower bound
\(T\). Since \(N^2<2^{17}\), the normalized recording cost is at most
\(\mu=(2+2/N)(17/2)/N+4/N\).

The unweighted normalized cost of power arrays in the map estimates
is at most \((1-x^2)/2\). In the joint breadth estimates, the normalized
quadratic expense outside the depth and defect terms is at most
\(x(1-x)/2+\mu\), coming from \(du/2\) and the recording cost.
On a cell \([L,U]\subseteq[1/2,1]\), both expressions use
\(x=L\) for the upper bound. For the linear and quadratic corrections
in \(1/n\), the computation uses the larger interval \([0,1/265]\).
For \(x\le1/2\), use the coarse map and lift estimates with cubic
deficit at least \(5n^3/432\) and normalized cost at most
\(3/2+16/N+9/16+1/2+\mu\). These changes remove the extension weight
from the comparison while keeping a bound on the sum over all
recorded choices.
[Exact computation](strict_all_ranks.py)

## Saturation and the binary endpoint

For \(330\le n\le528\), the
[unweighted array and orbit bounds](low_rank_saturated.md)
give a total at most \(2^{J(n+1)-n}\) for the saturated and
binary-endpoint cases, including all Frattini ranks. The finite
computation applies the same profile and metadata calculation as the
[intermediate rank computation](s3_intermediate_finite.md)
with the extension weight removed and the target multiplied by 54
equal to \(4n^3-12n^2-78n-116\).
[Exact computation](saturated_finite.cpp)

For \(n\ge529\) the [low rank bound](low_rank_saturated.md)
gives at most \(2^{Q(n)-1}\) for the saturated and binary-endpoint
cases of Frattini rank at most \(5n/8\). For the higher ranks use the
following split by the ordinary third lower central subgroup.

### Trivial third subgroup

Let \(u=\log_2|P'|\), \(\delta=n-d-u\), and \(r\) be the rank of
\(P'\). With \(\gamma_3(P)=1\), the fixed-data exponent is at most
\[
\frac12(d^2u+du)-r^2-(u-r)+(d-1)\delta-D
\]
with the orbit saving \(D\) from the low-rank proof. Since
\(d\ge5n/8\), \(r\le3n/8\), so the
[class-two metadata allowance](s3_class_two_intermediate.md)
applies. It is bounded by \(M_2n^2\) for \(n\ge N=529\), where
\[
 M_2=\bigl((3N/8)11+N+5\cdot11+4\bigr)/N^2 .
\]
Saturation gives \(s\le3/2+\sqrt{3n/4+1/4}\), hence
\(s/n\le S_*=3/(2N)+7/(8\sqrt N)\).

If \(d\ge3n/4\), use \(d^2(n-d)/2\le9n^3/128\) and
\(d(n-d)/2\le3n^2/32\), dropping the nonpositive terms after
substituting \(u=n-d-\delta\). Suppose \(5n/8\le d\le3n/4\).
When \(\delta\ge2\), use
\[
  d^2/2-d/2+1\ge25n^2/128-3n/8+1,
  \qquad d(n-d)/2\le15n^2/128.
\]
Dropping \(-r^2\) and the orbit saving gives the upper bound
\(2n^3/27-(35/128)n^2+3n/4\), before metadata.
When \(\delta\le1\), Lemma 6.1 gives \(r=u\), so
\(r\ge n/4-1>\binom{16}{2}\), \(s\ge17\), and \(sr\ge2d\).
Then \(D\ge d^2-2d(s+\delta)\), and the defect cost left after
substituting \(u=n-d-\delta\) is nonpositive.
The combined quadratic contribution is
\[
  d(n-d)/2-d^2-(n-d)^2
  \le-53n^2/128.
\]
Adding \(2ds\le(3/2)S_*n^2\) and \(2(n-d)\delta\le3n/4\)
bounds the remaining terms. The three estimates including metadata
are each less than \(J(n+1)-n\). The arithmetic computation verifies the
inequalities at \(N=529\), after division by \(n^2\). The terms
depending on \(n\) only improve for \(n\ge N\).
[Exact computation](saturated_class_two.py)

### Positive third subgroup

For \(n\ge529\), the positive-depth count at \(d\ge5n/8\) is
at most \(2^{J(n+1)-n}\).
[Positive-depth proof](cumulative_saturated_positive_depth.md)

## Summing the lower powers

The abelian group count is at most \(2^{n-1}\) for \(n\ge1\), by
bounding the number of partitions of \(n\) by its number of
compositions. Combining all cases yields
\[
  g(2^n)\le5\cdot 2^{J(n+1)-n}\qquad (n\ge330).
\]
Here \(Q(n)-1\) and \(n-1\) are both below \(J(n+1)-n\).
Cancellation for finite direct products implies \(g(2^r)\le
g(2^{m-1})\) for \(0\le r<m\). With \(n=m-1\) we get
\[
 \sum_{r=0}^{m-1}g(2^r)\le5m\, 2^{-(m-1)}g(2^m)<g(2^m)/8.
\]
The last inequality holds at \(m=331\) and its upper factor is
decreasing thereafter since \((m+1)/m<2\).
Together with the \(7/8\) bound for orders with nontrivial odd part,
this gives the cumulative comparison.
