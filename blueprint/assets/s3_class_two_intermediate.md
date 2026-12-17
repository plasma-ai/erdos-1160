# Weighted class-two kernels of intermediate Frattini rank

Let \(P\) have order \(2^n\) and ordinary nilpotency class two.
Write \(d\) for its Frattini rank, \(s\) for its Sims rank, and
\(r\) for the rank of its commutator subgroup. For \(n\ge128\),
the groups with \(5n/8\le d\le67n/100\) and \(r\ge\binom{s-1}{2}\),
weighted by \(2^{d^2/2+d(n-d)+13}\), have total weight at most
\(2^{-n}g(2^{n+3})\). The same upper bound holds if the weight
is the number of \(S_3\) extensions bounded by this factor.

## Weighted presentation bound

Write \(u=\log_2|[P,P]|\), \(\delta=n-d-u\), and \(e=u-r\).
The [fixed-data estimates](low_rank_saturated.md#fixed-data-estimates) apply with
\(t=X=0\), including at the binary endpoint. The unweighted
upper exponent for fixed presentation data, including
the multiplicity saving before its constant, is

\[
\frac{d^2u+du}{2}-r^2-e+(d-1)\delta-D,\qquad
D=\max(0,(d-s-\delta)_+^2-(2d-s-sr)_+^2/4).
\]

The number of recorded data choices has a sharper bound when
the nilpotency class is two. The ranks \(d,r,s\) have at most
\((n+1)^3\) choices. The flag dimensions and the auxiliary
function have at most \(2^{r-1}\) and \(n^r\) choices,
respectively. The relative orders have at most \(2^{n-1}\)
choices. There are no higher-layer generators or positive
breadths. The multiplicity dimensions have at most
\((n+1)^2\) choices and the multiplicity constant is less than
four bits. Since \(r\le u\le3n/8\), a common allowance is

\[
J_2(n)=\frac{3n}{8}(1+\log_2 n)+n+5(1+\log_2 n)+4.
\]

Every term of \(J_2(n)/n^2\) decreases for \(n\ge128\),
so \(J_2(n)\le M n^2\), where \(M=J_2(128)/128^2\).
All cases below use this same allowance. Taking the maximum
fixed-data weighted exponent and adding \(J_2(n)\) bounds the
total across the cases.

## The three defect ranges

If \(\delta\le1\), then \(e=0\), \(r=u\ge33n/100-1\),
and \(r\le\binom{s}{2}\) gives \(s\ge6\). Hence \(sr\ge2d\)
for these \(n\), and \(D\ge d^2-2d(s+\delta)\).
Substitute the extension weight and \(u=n-d-\delta\) to get
the exponent

\[
\frac{d^2(n-d)}2+\frac{3dn}2-2d^2-r^2
 -\left(\frac{d^2}2-\frac{5d}2+1\right)\delta+2ds+13+J_2(n).
\]

The coefficient of \(\delta\) is nonpositive.
The main term is at most \(2n^3/27\) and
\(3dn/2-2d^2\le5n^2/32\).
Saturation gives \(s\le3/2+\sqrt{3n/4+1/4}\).
For \(n\ge128\), use
\(s/n\le3/256+7/88\), since \(3/4+1/(4n)\le(7/8)^2\)
and \(\sqrt n\ge11\). The combined upper bound is

\[
\frac{2n^3}{27}
 +\left(\frac5{32}-\frac{1089}{10000}
    +\frac{67}{50}\left(\frac3{256}+\frac7{88}\right)+M\right)n^2
 +\frac{33n}{50}+12.
\]

If \(\delta\ge2\), discard \(D\) and \(-e\). The raw weighted
bound is then

\[
\frac{d^2(n-d)}2+\frac{3dn}2-d^2-r^2
 -\left(\frac{d^2}2-\frac d2+1\right)\delta+13+J_2(n).
\]

Here \(3dn/2-d^2\le(5561/10000)n^2\), and the subtracted
coefficient is at least \(25n^2/128-67n/200+1>0\).
When \(\delta=2\), use \(e\le1\), so \(r\ge33n/100-3\).
This gives the upper bound

\[
\frac{2n^3}{27}
 +\left(\frac{5561}{10000}-\frac{25}{64}
               -\frac{1089}{10000}+M\right)n^2
 +\frac{53n}{20}+2.
\]

When \(\delta\ge3\), bound the defect term by its value
at three and discard \(-r^2\). The bound becomes

\[
\frac{2n^3}{27}
 +\left(\frac{5561}{10000}-\frac{75}{128}+M\right)n^2
 +\frac{201n}{200}+10.
\]

The Higman lower exponent at \(n+3\) is at least
\(2n^3/27+2n^2/9-4n/9-10/3\).
The rational computation checks that its difference from each upper bound
exceeds \(n\) at \(n=128\).
Each difference divided by \(n\) increases for \(n\ge128\),
which proves the weighted comparison. Run
[`python3 s3_class_two_intermediate.py`](s3_class_two_intermediate.py) from this directory.
The program uses the Python standard library.
[Computation source](s3_class_two_intermediate.py)
