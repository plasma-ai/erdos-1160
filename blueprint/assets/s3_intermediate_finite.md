# Exact comparison for intermediate Frattini ranks through kernel exponent 528

For each \(95\le n\le528\), the weighted count of nonabelian groups
of order \(2^n\) with Frattini rank \(d\), Sims rank \(s\), and
second-layer rank \(r\) satisfying
\(5n/8\le d\le67n/100\) and \(r\ge\binom{s-1}{2}\) is at most
\(2^{-n}g(2^{n+3})\). The weight is \(2^{d^2/2+d(n-d)+13}\).
The count includes every ordinary depth and the binary endpoint.

The integer computation uses the array bound, orbit saving, and per-profile
metadata from the low-rank count.
[Fixed-data estimates](low_rank_saturated.md#fixed-data-estimates) ·
[Metadata](low_rank_saturated.md#finite-interval) ·
[Computation source](s3_intermediate_finite.cpp)
Use \(u=\log_2|\gamma_2(P)|\), \(t=\log_2|\gamma_3(P)|\),
\(\delta=n-d-u\), \(v=u-t\), and \(e=v-r\). The exponent before
metadata is at most

\[
\frac{d^2u+du}{2}-r^2-e+\binom t2+(d-1)\delta+X-D
+\frac{d^2}{2}+d(n-d)+13 ,
\]

where \(D=\max(0,(d-s-\delta)_+^2-(2d-s-sr)_+^2/4)\). At fixed \(n,d,u,s,t\), every feasible \(r\) is at least \(r_*=\max(1,\binom{s-1}{2},v-\binom{\delta}{2})\). With \(v\) fixed, \(-r^2-e-D\) decreases in \(r\), so substituting \(r_*\) gives an upper bound. The metadata estimate bounds each choice count uniformly over the feasible \(r\).

For \(t=0\), use \(X=0\). For \(t>0\), put
\(\ell=su-\binom{d-s}{2}\) and \(C=(u^2-v^2-3t-2v+2)/2\).
The bound \(s\min(C,su(B-1))+\ell B\) for \(X\) is piecewise
linear on the integer interval \(\lceil t/s\rceil\le B\le t\).
Test the two endpoints and the two integers around \(1+C/(su)\),
clipped to the interval. A preliminary comparison can bound all
the depths for fixed \(n,d,u,s\) together, using the same
interval estimate as in the low-rank proof. If that bound
fails, the computation tests each individual depth.

The target before rounding is the Higman lower exponent at
\(n+3\) minus \(n\), namely

\[
\frac{2n^3}{27}+\frac{2n^2}{9}-\frac{13n}{9}-\frac{10}{3}.
\]

The comparison uses integers after multiplying by 108, which
covers the denominators of the target and the orbit correction.
The allowance includes the number of dimension and profile
choices, so the bound covers the total over all depths and
ranks in the stated interval. The same computation checks the remaining
higher ranks separately. [Higher-rank comparison](s3_high_rank_bridge.md)

For \(n\ge529\), the class-two and positive-depth estimates bound
the intermediate-rank total by \(2^{1-n}g(2^{n+3})\).
[Class-two comparison](s3_class_two_intermediate.md) ·
[Positive-depth comparison](s3_deeper_intermediate.md)

Run from this directory with a C++17 compiler.

```sh
c++ -std=c++17 -O3 s3_intermediate_finite.cpp -o ./s3_intermediate_finite
./s3_intermediate_finite
```
