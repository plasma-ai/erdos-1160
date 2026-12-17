# An unweighted count for saturated 2-groups of positive ordinary depth

For every integer \(n\ge529\), the number of groups of order \(2^n\)
whose Frattini rank \(d\) satisfies \(d\ge5n/8\), whose second ordinary
lower central layer rank \(r\) satisfies \(r\ge\binom{s-1}{2}\) for
the Sims rank \(s\), and whose ordinary third lower central subgroup
is nontrivial, is at most
\[
2^{J(n+1)-n},\qquad
J(k)=\frac{2k^3}{27}-\frac{4k^2}{9}+\frac{2k}{9}-2.
\]
The function \(J(k)\) is a lower exponent for \(g(2^k)\). [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

Use \(u=\log_2|P'|\), \(t=\log_2|\gamma_3(P)|\),
\(\delta=n-d-u\), and \(e=u-t-r\), and write \(B\) for the sum of
the breadths. Let \(\ell=su-\binom{d-s}{2}\), \(L=s^2u+\ell\),
and \(D\) be the multiplicity saving. The fixed-data exponent is
bounded by
\[
E=\frac{d^2u+du}{2}-r^2-e+\binom{t}{2}+(d-1)\delta+X-D.
\]
The width constraint is \(t/s\le B\le t\), and \(B\) is a positive
integer. The bounds on the breadth term give
\[
X\le LB-s^2u,\qquad
X\le \ell+\frac{t}{s}L_+\quad\text{if }\ell<0.
\]
The second inequality follows by maximizing
\(s\min(C,su(B-1))+\ell B\) over \(B\ge1\) and using \(C\le ut\).
The metadata, including the additive constant in the orbit bound,
cost at most \(Mn^2\), where
\[
N=529,\qquad M=\frac{(2N+4)11+4N+5}{N^2}<\frac1{20}.
\]
[Fixed-data, breadth and metadata bounds](low_rank_saturated.md)
[Metadata coefficient](s3_deeper_intermediate.md)

## Ranks from five eighths to 67 percent of the exponent

Use the five fixed-case exponents from the [weighted intermediate-rank estimate](s3_deeper_intermediate.md) and its [rational computation](s3_deeper_intermediate.py). The weight costs at least \((55/128)n^2+13\) exponent bits throughout this interval, so subtract this amount from all five expressions.

In the third case, \(sr\ge2d\) implies \(s\ge12\). In fact for \(s\le11\), \(sr\le s\binom{s}{2}\le605<5N/4\). Therefore the coefficient of the second square in the [large-core estimate](s3_deeper_intermediate.md#a-large-core) saves at least
\[
u\left(\frac{23}{162}-\frac{10}{19\cdot12}\right)>\frac{u}{12}
\]
in the quadratic term, after expansion of the first completed square. Writing \(R=P_0/s\) in the large-core estimate, the linear cross term has coefficient \(-10R/19\). Optimizing against \(-uz^2/12\) costs at most \((300/361)R^2/u\). Thus the linear coefficient \(6500/361\) is reduced to \(3900/361\), using \(R^2/u\le13n\) from the endpoint bounds in the large-core estimate.

## Ranks above 67 percent of the exponent

Here \(u\le33n/100\) and \(s\le3/2+\sqrt{2u+1/4}\), by
\(\binom{s-1}{2}\le r\le u-t\). In particular \(s/n\le1/25\)
for \(n\ge N\), using \(\sqrt{2u+1/4}\le(5/6)\sqrt n\).
Consequently
\[
\ell\le sn+d/2-d^2/2\le-9n^2/50.
\]

If \(u<n/4\), saturation gives \(s^2\le2u+3s\), so
\(L/n^2\le1/8+3/100-9/50=-1/40\). Then \(X\le0\).
The leading term \(d^2u/2\) is bounded by \(9n^3/128\), using
\(d\le n-u\) and maximizing at \(u=n/4\). The remaining terms
and metadata cost at most \((1/8+1/32+1/4+1/20)n^2\).
These bounds use \(du/2\le n^2/8\), \(t\le u<n/4\), and
\(d\delta\le n^2/4\).

Suppose \(u\ge n/4\), so \(d\le3n/4\). If \(sr\ge2d\) then
\(D\ge d^2-2d(s+\delta)\). Bound the leading term by
\(2(n-\delta)^3/27\) and absorb the defect terms \((3d-1)\delta\)
by \((2/27)n^2\delta\le(2/27)(n^3-(n-\delta)^3)\).
Combining the \(\ell\) and orbit terms gives
\[
E\le\frac{2n^3}{27}+\frac{du}{2}-\frac{3d^2}{2}
 +s(u+3d)+\frac d2+\frac{t^2}{2}+\frac{t}{s}L_+.
\]
Here \(du/2-3d^2/2\le-14n^2/25\), since it is at most
\(dn/2-2d^2\), a decreasing function on the rank interval.
Also \(s(u+3d)\le(5/2)sn\le n^2/10\).
For \(L\le0\), we have \(t^2/2\le n^2/16\).
For \(L>0\), put \(z=d-2u\ge0\) and
\(P_0=s(4u+d)+d/2\). Using \(s^2\le2(u-t)+3s\) gives
\(L\le P_0-2uz-2ut\le P_0-2ut\). The quadratic in \(t\) then
has maximum
\[
\frac{t^2}{2}+\frac{t}{s}L\le\frac{P_0^2}{4s(2u-s/2)}
\le\frac{5P_0^2}{38us}\le3sn.
\]
The last two inequalities use \(s/u\le1/5\) and
\(P_0/s\le4u+5d/4\le(23/10)n\). Thus in either case
\(E+Mn^2\le2n^3/27-(29/100)n^2+n/2\).

If \(sr<2d\), then \(s^2\le(13/44)n\). For \(s\le12\) use
\(144\le(13/44)N\). For \(s\ge13\) use
\(s(s-1)(s-2)\le2sr<3n\) and the fact that
\(s/((s-1)(s-2))\) decreases for \(s\ge13\). It follows that
\(s/n\le1/42\), \(s^2<3n/10\), and \(r<3n/20\). Hence
\[
\frac{L}{n^2}\le \frac{3}{10}\frac{33}{100}+\frac1{42}
  +\frac3{8N}-\frac{(67/100)^2}{2}< -\frac1{10}.
\]
For \(\delta\le1\), Lemma 6.1 gives \(e=0\). Then
\(t=u-r\ge n/10\), so \(B\ge t/s\ge42/10\) forces \(B\ge5\)
and \(X\le-n^2/2\). For \(\delta\ge2\), use \(X\le\ell\)
and retain the defect term
\(-(d^2-d+2)\delta/2\le-d^2+d-2\), by substituting
\(u=n-d-\delta\) in the terms \((d^2u+du)/2+(d-1)\delta\).
This substitution also allows discarding the defect term for
\(\delta\le1\). In both cases use \(du/2\le n^2/8\) for the
term with \(u\) replaced by \(n-d\), and \(t^2/2\le n^2/16\).
For \(\delta\le1\) the resulting exponent with metadata is at most
\(2n^3/27-(21/80)n^2\). For \(\delta\ge2\) it is at most
\(2n^3/27+(1/8+1/16+1/20-9/50-(67/100)^2)n^2+n\).

## Comparison and summation

Each exponent above includes the full allowance for the number of
recorded data choices. The common allowance and the maximum over
these cases bound their union. The computation uses rational arithmetic
to check that every exponent is at most
\[
J(n+1)-n=\frac{2n^3}{27}-\frac{2n^2}{9}-\frac{13n}{9}-\frac{58}{27}.
\]
For each bound \(an^3+bn^2+cn+d_0\), the difference divided by
\(n^2\) is bounded below by its value at \(N\) whenever
\(a\le2/27\), \(c\ge-13/9\) and \(d_0\ge-58/27\), as in the
computation. Run [`python3 -B cumulative_saturated_positive_depth.py`](cumulative_saturated_positive_depth.py).
