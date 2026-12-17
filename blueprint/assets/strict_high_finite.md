# Finite high-rank range for strictly nonsaturated cofactor-three kernels

Let \(96\le n\le264\). Consider a nonabelian 2-group \(P\) of order \(2^n\)
and Frattini rank \(d\ge5n/8\). Write \(s=h+1\) for its Sims rank and \(M\)
for the rank of \(\gamma_2(P)/\gamma_3(P)\). Suppose \(h\le M<\binom h2\).
The extensions of these kernels with odd part three number at most
\(2^{-n}g(2^{n+3})\) when neither Sylow subgroup is normal, and at most
\(2^{-n}g(2^{n+2})\) for the normal Sylow cases.
At \(n=95\) both estimates hold with \(2^{-50}\) in place of \(2^{-n}\).

Let \(J(m)=2m^3/27-4m^2/9+2m/9-2\). The [extension
weights](cofactor_three_cutoff_320.md#the-kernel-exponents-at-least-265)
reduce the comparison to bounding the sum of the kernel counts weighted by
\(2^{d^2/2+d(n-d)+13}\) by \(2^{J(n+3)-n}\). The same bound implies the
normal Sylow comparison because at \(d\ge5n/8\) the
difference between the two logarithmic action weights exceeds
\(J(n+3)-J(n+2)\). The integer computation tests each of three sets of profiles
against \(\frac12\lfloor2J(n+3)\rfloor-n-2\) after restoring the weight.
The two extra bits cover their sum.

## Coarse screens

Use \(w=n-d\) and \(C_d=\binom d2\). For the [elementary kernel
bound](low_rank_saturated.md#fixed-data-estimates)
\(2^{ndw/2}\), add \(\lceil\log_2(n+1)\rceil\) bits for the screened ranks.

At all remaining ranks, the [coarse ordinary map and lift
estimate](low_rank_strict_nonsaturation.md#large-h-and-the-interval-checks)
bounds the commutator exponent by
\[
\frac{d^2w}{2}-\frac{h(2d-n)n}{2}
+2d^2+4dw+16n+\frac9{16}w^2.
\]
The power arrays cost at most \((n^2-d^2)/2\). The common data allowance
\((2n+2)\lceil\log_2 n\rceil+4n\) counts the recorded Sims data and breadth
sequences. The computation computes the smallest \(h\) for which this bound
suffices at each rank. The bound decreases in \(h\) since \(2d>n\).

For the remaining \((d,h,M)\), the [alternating map count and flag
gain](cofactor_three_all_ordinary.md#smaller-map-counts-near-the-endpoint)
give a fixed-data map exponent \(A\) and a bound
\(F=sM-\binom h2-\operatorname{flag\_gain}(h,M)\) for the number of
selected weight-two relations. The \(M\) defining weight-one commutators
equal their corresponding second-layer generators exactly. Each of the
other \(C_d-M\) weight-one commutators contributes at most \(w-M\) bits
beyond its leading residues. The weight-two and higher commutators together
contribute at most \(F(w-M)+s\binom{w-M}{2}\). Use the same power array and
common data allowances, with the latter covering both coarse presentation
screens together.

## Fine profile count

Write \(u=\log_2|\gamma_2(P)|\), \(t=\log_2|\gamma_3(P)|\),
\(\delta=w-u\), \(e=u-t-M\), and \(v=M+e\). Lemma 6.1 gives
\(e\le\binom{\delta}{2}\). For the fine ordinary estimate the commutator and
power array exponents are at most
\[
A+(C_d-M)(u-M)+Ft+s\binom t2,\qquad
dw-\delta+Mt+(M-1)e+\binom t2 .
\]
For the commutator count use the selected indices of Proposition 2.4,
\(u-M\) available bits beyond the weight-one residues, and
\(\sum_{i\ge3}r_i m_{i+1}\le\binom t2\). For the power count use
Theorem 3.1 and \(\sum_{i\ge3}(s_i m_{i+1}+\binom{s_i}{2})=\binom t2\).

Alternatively, the [joint array bound](low_rank_saturated.md#fixed-data-estimates)
at fixed data and multiplicity dimensions has exponent at most
\[
\frac{d^2u+du}{2}-M^2-e+\binom t2+(d-1)\delta+X-D+4,
\quad
D=\max\left(0,(d-s-\delta)_+^2-
\left\lfloor\frac{(2d-s-sM)_+^2}{4}\right\rfloor\right).
\]
Indeed, if \(z=\dim Z_0\) and \(k=\dim K\) in Section 13, the net
contribution is \(-z^2+k(d+z-k-sM)\). Use
\((d-s-\delta)_+\le z\le d-s\) and maximize the integer quadratic in
\(k\). The four bits cover the two factors \(\pi_\infty(2)^{-1}\).
Proposition 13.1 supplies multiplicity by varying bases of \(Z_0\)
while fixing the recorded data and the core. Proposition 13.2 prescribes
\(skM\) core-to-outside residues after fixing the full power array, the
core-to-core residues and the coordinate subspace \(K\). By Remark 6.4
this applies to the conditional contributions of (55), so the sharper
power and breadth bounds still apply. Sections 13.1 and 13.2 establish
these two steps for all nonabelian groups. The computation charges at most
\(2\lceil\log_2(n+1)\rceil\) bits for \(z,k\), and uses the raw joint
bound whenever the saving after these charges is nonpositive.

For \(t=0\), \(X=0\). Otherwise set \(L=su-\binom{d-s}{2}\) and
\(C=(u^2-v^2-3t-2v+2)/2\). Equations (78) and (82) give
\[
X\le\max_{\lceil t/s\rceil\le b\le t,\ b\in\mathbb Z}
\bigl[s\min(C,su(b-1))+Lb\bigr].
\]
The computation tests the endpoints and the two clipped integers around
\(1+C/(su)\). The sharper \(C\) subtracts the adjacent products and
higher-layer squares from \(u^2-v^2\), as in the cited joint array bound.

The metadata allowance for a fine profile is the sum of the rounded-up
binary logarithms of these counts.

- The relative-order arrays at weights one and two number at most
  \(\binom{d+\delta-1}{\delta}\binom{M+e-1}{e}\).
- A flag increment \(i\) at position \(j\), \(2\le j\le s\), allows
  at most \((j-1)!/(j-1-i)!\) assignments to the corresponding block
  of the auxiliary function. The computation takes the coefficient of \(x^M\)
  in the product with these coefficients for \(1\le i\le j-1\).
- For \(t>0\), each of the \(t-1\) gaps between higher-layer order units
  lies within a relative order, between generators, or between layers.
  This gives at most \(3^{t-1}\le2^{\lceil8(t-1)/5\rceil}\) choices.
  The defining pairs have at most \((s\max(M,t))^t\) choices. By
  equation (81) the breadth sequence has at most \(2^t\) choices.
  Each count is one if \(t=0\).
- The five independent profile parameters \(d,h,M,\delta,e\) have
  at most \((n+1)^5\) choices at fixed \(n\).

The [integer computation](strict_high_finite.py) takes the smaller of the
ordinary and joint estimates with these allowances. [Li and Qiao,
Sections 2, 3, 5, 6 and 13](https://arxiv.org/html/2610.14509v3)


At \(n=95\), the fine profiles are at most 90 half-bits above the
common target, yielding the allowed factor of \(2^{45}\). The other
two sets still satisfy the original target.
