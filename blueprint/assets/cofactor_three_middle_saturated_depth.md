# Finite cofactor-three count at intermediate and nearby higher ranks

For every \(47\le n\le264\), consider the nonabelian kernels \(P\)
of order \(2^n\) with Frattini rank \(5n/8\le d<2(n-d)+5\).
Write \(s\) for the Sims rank and \(r\) for the second lower
central layer rank. Suppose \(r\ge\binom{s-1}{2}\).
For this family the normal-Sylow weighted count is at most
\(2^{J(n+2)-n}\), and the neither-normal weighted count is at most
\(2^{J(n+3)-n}\), where

\[
J(a)=2a^3/27-4a^2/9+2a/9-2.
\]

The weights count extensions of the given kernels in the respective
Sylow cases. The general normal-Sylow weight is
\(2^d+|\mathrm{GL}(d,2)|_3\le2^{6d/5+1}\le2^{n+1}\) in this
rank band. The last inequality follows from \(3d<2n+5\) and
\(n\ge47\). The general \(S_3\) weight is
\(2^{d^2/2+d(n-d)+13}\).

The computation uses the [exact depth recurrence](cofactor_three_low_saturated_depth.md)
for the new range of \(d\). It handles ordinary class two with
elementary abelianization using a separate bound. In that case
\(t=\delta=0\), so Lemma 6.1 gives \(e=0\).
Consequently \(P'=\Phi(P)\) is central elementary abelian.
The normal count for this family uses \(2^{Q(n)+10n}\) kernels,
where \(Q(n)=2n^3/27-4n^2/9\), and the weight \(2^{n+1}\).
[Effective class-two kernel count](effective_frattini_class_two.md)

For the same class-two family in the \(S_3\) case, use the direct
marked action count instead of the general \(S_3\) weight.
Its fixed-\(n\) bound is
\((n+1)^4\,2^{2n^3/27+2n+1}\).
The computation checks both direct bounds against one quarter of
the respective target.
[Direct central elementary extension count](cofactor_three_class_two.md#neither-sylow-subgroup-is-normal)

The remaining profiles use the elementary rank count, the
coarse array estimate, or the exact depth recurrence. The rank
branch is bounded by one quarter of the target after summing
over ranks. The coarse and exact array branches similarly use
one quarter of the target after counting their recorded choices,
with a further factor of one quarter in the coarse branch.
Adding these contributions and the direct class-two branch
gives the claimed bounds. The exact tests retain the \(n\)-bit
gap after multiplying all exponents by 108.

The [integer computation](cofactor_three_middle_saturated_depth.cpp) takes
about two seconds to compile and run with a C++17 compiler. Run
these commands from this directory.

```sh
c++ -std=c++17 -O3 cofactor_three_middle_saturated_depth.cpp -o ./cofactor_three_middle_saturated_depth
./cofactor_three_middle_saturated_depth
```
