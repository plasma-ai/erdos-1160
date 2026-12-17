# Weighted kernels of intermediate Frattini rank and positive third layer

Let \(P\) be a group of order \(2^n\), and let \(d,s,r\) be
its Frattini rank, Sims rank and second lower central layer rank,
respectively. For every \(n\ge529\), the groups with
\(5n/8\le d\le67n/100\), \(r\ge\binom{s-1}{2}\), and nontrivial
ordinary third lower central subgroup have total weight at most
\(2^{-n}g(2^{n+3})\) under the weight \(2^{d^2/2+d(n-d)+13}\).

The [fixed-data estimates](low_rank_saturated.md#fixed-data-estimates) use
\(u=\log_2|\gamma_2(P)|\), \(t=\log_2|\gamma_3(P)|\),
\(\delta=n-d-u\), \(e=u-t-r\), and
\(\ell=su-\binom{d-s}{2}\). Write \(L=s^2u+\ell\).
The weighted exponent is at most

\[
\frac12(d^2u+du)-r^2-e+\binom t2+(d-1)\delta+X-D
+\frac12d^2+d(n-d)+13 .
\]

Here \(D\) is the orbit saving and the breadth term satisfies

\[
X\le s\min(C,su(B-1))+\ell B,\quad
C\le\frac12(u^2-(u-t)^2)\le ut,\quad t/s\le B\le t.
\]

The metadata and the constant from the multiplicity factor add
at most \(J(n)=(2n+2)\lceil\log_2n\rceil+4n+3+
2\lceil\log_2(n+1)\rceil\). For \(N=529\), put

\[
M=\frac{(2N+4)11+4N+5}{N^2},\qquad
S_*=\frac{3}{2N}+\frac{7}{8\sqrt N}.
\]

Then \(J(n)\le Mn^2\) by monotonicity of
\((1+\log_2 n)/n\) and \((1+\log_2n)/n^2\).
Also \(s\le3/2+\sqrt{3n/4+1/4}\le 3/2+(7/8)\sqrt n\),
so \(s\le\sqrt n\) and \(s/n\le S_*\).
In particular,

\[
\ell\le-\frac12d^2+s(u+d)+\frac d2
\le-n^2/8 .
\]

We will use both \(X\le LB-s^2u\) and

\[
X\le\ell+\frac{t}{s}L_+ .
\]

The latter follows by maximizing in \(B-1\ge0\) with \(\ell<0\)
and using \(C\le ut\).

## A small second subgroup

If \(u<n/4\), the leading exponent \(d^2u/2\) is at most
\((4489/80000)n^3\). Use
\(X\le s u^2/2+sut\le 3n^{5/2}/32\). The terms \(du/2\),
\((d-1)\delta\), \(\binom t2\), and the quadratic extension
weight are at most \((67/800)n^2\), \(n^2/4\), \(n^2/32\)
and \(n^2/2\), respectively. Dropping the nonpositive terms
gives the first case in the computation, with
\(n^{5/2}\le n^3/\sqrt N\).

## A large core

Suppose \(u\ge n/4\), \(s\ge6\), and \(sr\ge2d\). Then
\(D\ge d^2-2d(s+\delta)\). Put \(z=d-2u\) and use

\[
\tfrac12d^2u=\frac2{27}(n-\delta)^3-Az^2,\qquad
A=(4d+u)/54\ge23u/162.
\]

The difference between the cubic at \(n\) and at \(n-\delta\)
absorbs \((5d/2-1)\delta\), since
\(n^3-(n-\delta)^3\ge n^2\delta\) and
\(2n^2/27\ge 5d/2\). After combining the remaining terms
with \(\ell\), the exponent including metadata is bounded by

\[
\frac{2n^3}{27}-Az^2-\frac5{128}n^2
+\frac{117}{50}sn+\frac{67}{200}n+13+Mn^2
+\frac12t^2+\frac{t}{s}L_+ .
\]

In fact the quadratic term before bounding in \(d\) is
\(3dn/2-5d^2/2\), which decreases on the specified rank band.
The linear term in \(s\) is at most \(s(u+3d)\le(117/50)sn\).

If \(L\le0\), use \(t^2/2\le9n^2/128\) and drop \(-Az^2\).
For \(L>0\), saturation gives \(s^2\le2(u-t)+3s\). Put
\(P_0=s(4u+d)+d/2\). Expanding \(\ell\) and dropping
nonpositive terms yields \(L\le P_0-2uz-2ut\). Hence

\[
\frac12t^2+\frac{t}{s}L
\le\frac{(P_0-2uz)^2}{4s(2u-s/2)}
\le \frac{(P_0-2uz)^2}{(38/5)us}.
\]

The first inequality completes a square in \(t\), and the
second uses \(s/u\le4/\sqrt n\le1/5\).
In the last expression the coefficient of \(z^2\) is
\((10/19)u/s\le(5/57)u\).
Subtracting \(Az^2\) leaves a negative square term with
coefficient at least \(u/20\). Completing this square gives

\[
\frac{(P_0-2uz)^2}{(38/5)us}-Az^2
\le\frac5{38}s\frac{(P_0/s)^2}{u}
+\frac{500}{361}\frac{(P_0/s)^2}{u}.
\]

Here \(P_0/s\le4u+13d/12\).
The expression \((4u+13d/12)^2/u\) increases in \(u\) on
\([n/4,n-d]\), because \(13d/12<n\le4u\).
At \(u=n-d\) the expression divided by \(n\) becomes
\((4-35x/12)^2/(1-x)\) with \(x=d/n\). Its maximum on the
rank band is at an endpoint, since the sign of its derivative
changes only from negative to positive at \(x=22/35\).
Both endpoints are below 13. This gives the third case in the
computation, with the extra terms \((65/38)sn+(6500/361)n\).

## A small core

If \(s<6\) or \(sr<2d\), then \(s^2\le11n/40\).
For \(s\le12\), use \(144\le11N/40\). Otherwise
\(s(s-1)(s-2)\le2sr<(67/25)n\), and
\(s/((s-1)(s-2))\) decreases for \(s\ge13\).
It follows that \(s/n\le1/43\), \(r\le11n/80\), and

\[
L/n^2\le \frac{11}{40}\frac38+\frac1{43}
+\frac{67}{200N}-\frac{25}{128}\le -\frac1{16}.
\]

Drop \(D,r^2,e\). The base weighted expression including
metadata, before \(X+\binom t2\), is at most

\[
\frac12d^2(n-d)+\frac32dn-d^2
-\left(\frac12d^2-\frac12d+1\right)\delta+13+Mn^2 .
\]

The quadratic coefficient \(3dn/2-d^2\) is at most
\((5561/10000)n^2\).
If \(\delta\le1\), then \(e=0\) and
\(B\ge t/s\ge43(33/100-11/80-1/N)>8\).
Thus \(X\le-n^2/2\). If \(\delta\ge2\), use \(X\le\ell\le
-n^2/8\) and bound the negative defect term by its value at two.
Both cases use \(t^2/2\le9n^2/128\).

The rational computation checks each numerical comparison.
Subtract the corresponding upper exponent
from the Higman lower exponent
\(2n^3/27+2n^2/9-4n/9-10/3\). The difference is larger than \(n\)
at \(N\). It remains larger than \(n\) for all \(n\ge N\), using
the nonnegative cubic deficit and dividing the difference by \(n\).
The estimates all use the common metadata allowance, so the
maximum over the cases gives the claimed bound for their total.
Run [`python3 s3_deeper_intermediate.py`](s3_deeper_intermediate.py) from this directory.
The program uses the Python standard library.
[Computation source](s3_deeper_intermediate.py)
