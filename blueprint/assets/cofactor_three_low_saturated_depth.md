# Finite saturated cofactor-three bounds with exact depth

The [integer computation](cofactor_three_low_saturated_depth.cpp) verifies the
following two inequalities for each \(49\le n\le264\).
\[
\begin{aligned}
\sum_{[P]}2^{n+1}&<2^{J(n+2)-n},\\
\sum_{[P]}2^{d^2/2+d(n-d)+13}&<2^{J(n+3)-n},\\
J(a)&=2a^3/27-4a^2/9+2a/9-2.
\end{aligned}
\]
The sum is over nonabelian 2-groups of order \(2^n\), Frattini rank
\(d\le5n/8\), and \(r=r_2\ge\binom{s-1}{2}\) for Sims rank \(s\).
This includes the binary endpoint. The weights apply to the normal
Sylow cases and the neither-normal \(S_3\) cases, respectively, as in
the [cofactor-three tail proof](cofactor_three_cutoff_320.md).

Use the [saturated profile proof](low_rank_saturated.md)
for its rank bound, coarse breadth bound, profile parameters, and
multiplicity count. The computation first tries those bounds. It checks
every possible \(r\) on the remaining profiles rather than assuming
the exact depth bound decreases with \(r\). [Li and Qiao, Sections 2, 3, 4, 5, 6, 13 and 14](https://arxiv.org/html/2610.14509v3)

## Prescribed higher commutators

Fix the recorded data and full power array in Proposition 4.2 of
Li and Qiao. Write \(x=s_i\), \(y=s_{i+1}\), and \(R=m_{i+1}\).
For one core slice with breadth cap \(b_i\), suppose \(k\) of its
values are prescribed by the defining identities of the chosen
weight-\((i+1)\) generators. They are distinct basis elements modulo
\(2L_{i+1}\), so the subgroup that they generate has order \(2^\sigma\)
with \(\sigma\ge k\). Each image supergroup of order \(2^{b_i}\) must
contain this subgroup. Applying Lemma 2.7(iii) in the quotient bounds
the image-supergroup choices by
\(2^{(b_i-\sigma)(y-b_i+1)}\). After choosing the supergroup, only
\(r_i-k\) generator images remain free. This saves
\(\sigma(y-b_i+1)+kb_i\ge k(y+1)\) bits from the original slice bound.

Summing over slices saves \(r_{i+1}(y+1)\). Each of those defining
relations is among the selected relations of Proposition 2.4 and has
zero tails past layer \(i+1\). In Proposition 5.10 these tails were
freely counted among the core-input coordinates. Removing them saves
another \(r_{i+1}(R-y)\). The two changes therefore save
\(r_{i+1}(R+1)\) bits on this transition. The outside-input breadth
savings and the multiplicity constraints use different positions.
[Li and Qiao, Lemma 2.7(iii)](https://arxiv.org/html/2610.14509v3#S2.Thmtheorem7) · [Proposition 4.2](https://arxiv.org/html/2610.14509v3#S4.Thmtheorem2) · [Proposition 5.10](https://arxiv.org/html/2610.14509v3#S5.Thmtheorem10)

## The depth recurrence

Write \(u=\log_2|P'|\), \(t=\log_2|\gamma_3(P)|\), \(v=u-t\),
\(\delta=n-d-u\), and \(e=v-r\). Put \(\eta=1+\min(\delta,e)\).
All layers from the second on have exponent at most \(2^\eta\).
Indeed their exponents divide both the exponent of \(L_1\) and that
of \(L_2\), since the bracket of one layer with the core generates the
next layer. An abelian layer of order \(2^x\) therefore has rank at
least \(\lceil x/\eta\rceil\).

At a state \((x,R)\) with layer index \(i\ge3\), choose a next layer
\(1\le y\le\min(R,sx)\) and breadth \(\lceil y/s\rceil\le b\le\min(x,y)\).
Set \(C=\binom{d-s}{2}\). By (78), Theorem 3.1, and the prescribed
commutator saving, an upper bound on the exponent for this transition
plus the weight-\(i\) power choices is
\[
 \max_{\lceil x/\eta\rceil\le a\le x}
 \{a[R+s(R-y+b)]+(a-1)(x-a)\}
 +b\{s(y-b+1)-C\}-\lceil y/\eta\rceil(R+1).
\]
The maximum in \(a\) is attained at one of the two integers around the
quadratic vertex, clipped to the indicated range. Add the continuation
from \((y,R-y)\). For a terminal state take only the power cost
\(\max_a(a-1)(x-a)\).

At the first transition the source layer has order exponent \(v\),
known rank \(r\), and remaining depth \(t\). The counted first and
second power words and leading commutators give the common exponent
\[
(d^2+d)u/2-r^2-e+(d-1)\delta.
\]
The first transition uses only the breadth, core tails, and prescribed
commutator saving. Its core tails cost at most \((sr-F)(t-y)\),
where \(F\) is the sum of the lower bounds
\(\max(0,k-2,\binom{k-1}{2}-\binom{s}{2}+r)\) on the recorded
dimensions \(d_{k-1}\). This is the same selected-relation refinement
as in the [strict case](low_rank_strict_finite.md). When \(t=0\),
there is no transition. The multiplicity saving applies at the end.
When \(2\delta\le d-s\), use \(d+\max(0,d-s-\delta)\) in place of
\(2d-s\) in its linear coefficient. This follows by maximizing
\(-z^2+kz\) over \(z\ge\max(0,d-s-\delta)\) for \(k\le d-s\).

## Recorded choices and the finite sum

For layers of weight at least three, choose the defining commutators
in lexicographic order. Any minimum generating subset remains valid
in that order, with its own associated relative orders. At a transition
there are at most \(N=sx\) candidate pairs, or \(N=sr-F\) in the
first transition. The count of defining choices is at most the maximum
of \(\binom{N}{a}\) for \(a\le y\), or exactly the binomial ceiling
at \(a=y\) when \(\eta=1\). Add this cost within the recurrence. The
computation uses \(\binom{N}{a}\le\min(2^N,(N+1)^a,(3N/a)^a)\) and
symmetry in \(a\) to bound the logarithm by integers.

For the second-layer auxiliary function, each positive flag step
chooses its first index from at most \(k-1\) options. The choices
therefore number at most \((s-1)!(s-1)^{r-s+1}\). The possible
deeper layer sizes, ranks, and relative orders number at most
\(3^{t-1}\) when \(t>0\), by the composition count in the saturated
profile proof. If \(\eta=1\), every deeper layer is elementary
abelian, so the sizes alone specify those data and there are at most
\(2^{t-1}\) choices. Use \(3^5<2^8\) and add \(t\) bits for breadth
sequences. All other profile factors are as in the saturated proof.

The programmed bounds leave at least two bits per counting branch
for the sum over branches. Each branch also counts its recorded data,
profile indices, and multiplicity dimensions. The elementary rank
branch uses a separate rank count. The computation compares both requested
bounds by scaling the exponents by 108.

```sh
c++ -std=c++17 -O3 cofactor_three_low_saturated_depth.cpp -o ./cofactor_three_low_saturated_depth
./cofactor_three_low_saturated_depth 49 264
```
