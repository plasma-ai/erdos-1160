# Group counts at Frattini rank at most five eighths of the order exponent

Let \(P\) have order \(2^n\). Write \(d\) for its Frattini rank and
\(r\) for the rank of \(\gamma_2(P)/\gamma_3(P)\) in the ordinary
lower central series. Let \(s\) be the Sims rank. For every \(n\ge265\),
the number of nonabelian isomorphism classes satisfying
\(d\le5n/8\) and \(r\ge\binom{s-1}{2}\) is at most \(2^{Q(n)-1}\),
where \(Q(n)=2n^3/27-4n^2/9\). This includes the saturated
range and the binary endpoint, at every ordinary nilpotency class.

## Fixed-data estimates

Use \(u=\log_2|\gamma_2(P)|\), \(t=\log_2|\gamma_3(P)|\),
\(v=u-t\), \(\delta=n-d-u\), and \(e=v-r\). Write \(r_i,s_i,m_i\) for the rank, order exponent and subgroup
order exponent of the ordinary lower central layers. Lemma 6.1
gives \(e\le\binom{\delta}{2}\).

In equation (87), omit the nonpositive \(\Delta_p\). The first two
power-word contributions are at most \(du+(d-1)\delta\) and
\(rt+(r-1)e\). Each deeper contribution is at most
\(s_i m_{i+1}+\binom{s_i}{2}\). These sum to \(\binom{t}{2}\) because
\(\sum_{i\ge3}s_i=t\). With the term \((\binom{d}{2}-r)u\) from (87),
this gives the fixed-data exponent bound

\[
E\le \tfrac12(d^2u+du)-r^2-e+\tbinom{t}{2}+(d-1)\delta+X.
\]

If \(t=0\), then \(X=0\). For \(t>0\), let \(B=\sum_i b_i\) be
the total breadth and \(\ell=su-\binom{d-s}{2}\).
In equation (78), \(r_i+s_{i+1}-b_i+1\le u\) whenever \(b_i\ge1\).
Lemma 6.2 gives \(T_{\rm core}\le su(B-b_2)\). Also, with \(v=u-t=s_2\),

\[
2T_{\rm core}\le u^2-v^2-3t-2v+2.
\]

Indeed \(T_{\rm core}\le\sum_{j\ge i+2}s_i s_j\) for \(i\ge2\).
The squares for \(i\ge3\) sum to at least \(t\) and the adjacent products
sum to at least \(v s_3+(t-s_3)\ge v+t-1\). Using \(b_2\ge1\) and
equation (80) gives

\[
X\le s\min(C,su(B-1))+\ell B,\qquad
C=(u^2-v^2-3t-2v+2)/2,\quad \lceil t/s\rceil\le B\le t.
\]

Corollary 14.1 assumes strict saturation. Theorem 6.3, Remark 6.4 and Propositions 13.1 and 13.2 also apply at \(r=\binom{s-1}{2}\). The multiplicity argument therefore applies at the binary endpoint with the nonpositive \(\Delta_p\) omitted. Proposition 13.1 uses minimality of the Sims core to obtain \(K\cap U=0\). The \(s(\dim K)r\) independent affine constraints of Proposition 13.2 act on leading coordinates of (55). Remark 6.4 permits subtracting that rank from the commutator exponent. The more precise power-word estimate in (87) and the breadth bound above leave those coordinates available.

Since \(\max(0,d-s-\delta)\le\dim Z_0\le d-s\), the net saving in the exponent is at least

\[
D=\max\left(0,\ \max(0,d-s-\delta)^2-
     \frac{\max(0,2d-s-sr)^2}{4}\right)
\]

before the additive constant. The zero alternative uses the raw count. The additive constant is less than 4 since \(\pi_\infty(2)>1/4\). [Li and Qiao, Theorem 6.3](https://arxiv.org/html/2610.14509v3#S6.Thmtheorem3) · [Remark 6.4](https://arxiv.org/html/2610.14509v3#S6.Thmtheorem4) · [Propositions 13.1 and 13.2](https://arxiv.org/html/2610.14509v3#S13.SS2) · [Corollary 14.1](https://arxiv.org/html/2610.14509v3#S14.Thmtheorem1)

For each rank with \(nd(n-d)/2+\lceil\log_2 n\rceil\le Q(n)-2\),
use the [elementary rank bound](odd_order_comparison.md#a-bound-by-frattini-rank-for-prime-powers) \(2^{nd(n-d)/2}\). The total at
those ranks is at most \(2^{Q(n)-2}\). At all other ranks, the
computations below show that the fixed-data exponent plus an allowance
for the recorded choices is at most \(Q(n)-2\). For the infinite
interval we use the following common allowance.

\[
J(n)=(2n+2)\lceil\log_2 n\rceil+4n+3+2\lceil\log_2(n+1)\rceil .
\]

This allowance covers the number of recorded data choices,
breadth sequences, multiplicity dimensions, and the constant
from the array count. The latter ranks contribute at most
\(2^{Q(n)-2}\), giving the stated bound after adding.

## Finite interval

The [integer computation](low_rank_saturated_finite.cpp) checks every profile for \(265\le n\le528\). At fixed \(d,u,t,s\), substitute the lower bound \(r_*=\max(1,v-\binom{\delta}{2},\binom{s-1}{2})\) on every feasible \(r\). The terms \(-r^2-e\) and \(-D\) both decrease with \(r\) while \(v\) is fixed. For \(t>0\) the maximum of the displayed bound for \(X\) over integer \(B\) occurs at an endpoint or one of the two integers around the kink. The program also checks \(108\le n\le264\) and \(d\le n/2\) in its [cofactor-fifteen mode](nonsolvable_cofactor_fifteen.md#other-low-rank-kernels).

The computation can first check an entire depth interval with \(d,u,s\)
fixed. Set \(r_*=\max(1,\binom{s-1}{2})\), use the largest
possible \(T=u-r_*\) for \(t\), and replace \(C\) by
\(C_*=(u^2-r_*^2)/2\). When \(\ell>0\), the bound
\(X\le sC_*+\ell T\) suffices. When \(\ell\le0\), maximize in
\(B-1\ge0\) to obtain, for positive \(t\),

\[
X\le \ell+\frac{\min(C_*,uT)}{su}(s^2u+\ell)_+ .
\]

The computation includes zero in this upper bound to cover \(t=0\),
uses \(r_*\) in the subtracted terms, and falls back to the exact
depth calculation if the resulting bound fails.

A profile-specific allowance reduces the finite cutoff. At fixed
\(d,u,t,s,r\), the relative-order arrays in the first two layers
number at most
\(\binom{d+\delta-1}{\delta}\binom{v-1}{e}\).
The positive flag increments in the second layer can be chosen
in at most \(\binom{r-1}{s-2}\) ways, and the auxiliary function
has at most \((s-1)^r\) choices. If \(t>0\), the choices of the
deeper layer ranks and relative orders number at most

\[
\sum_{j=1}^t\binom{t-1}{j-1}2^{j-1}\le 2^{2t-2}.
\]

Here \(j\) is the number of higher-weight generators. Their
defining commutator pairs have at most
\((s\max(r,t))^t\) choices and the breadth sequence has at most
\(2^t\) choices. There is one choice for all deeper data when
\(t=0\). There are at most \((n+1)^7\) choices for
\(d,u,t,s,r\) and the two multiplicity dimensions.

The computation rounds up the logarithms in these factors. It uses
\(\binom{j}{k}\le\min(2^j,(j+1)^k)\), bounds \(r\) above by
\(\min(v,\binom{s}{2})\), and uses
\(e\le\min(v-r_*,\binom{\delta}{2})\) for the order-array factor.
These metadata terms are nondecreasing in the separately supplied
upper bounds on \(t\) and \(v\), so the same allowance works when
checking the whole depth interval at once. The constants from
the multiplicity count add four bits.

## Infinite interval

Use \(N=529\), \(\lambda=1/\sqrt N\), and a rational interval
\([x,X_1]\) for \(d/n\), \([y,Y]\) for \(u/n\), \([l,S]\) for
\(s/\sqrt n\), and \([a,b]\) for \(t/n\). Repeatedly reduce the
upper endpoint of the Sims rank interval using

\[
s/\sqrt n\le 3\lambda/2+\sqrt{2(Y-a)+\lambda^2/4}.
\]

This follows from \(\binom{s-1}{2}\le r\le v\le n(Y-a)\).
Set \(R=(l-\lambda)_+(l-2\lambda)_+/2\), \(T=\min(b,Y-R)\),
and \(V=\max(R,y-T)\). For a feasible cell we have \(r/n\ge R\),
\(t/n\le T\), and \(v/n\ge V\). Saturation also requires
\(r\le\binom{s}{2}\), so

\[
\binom{\delta}{2}\ge e=v-r\ge N(V-S^2/2)_+ .
\]

Let \(\delta_*\) be the smallest nonnegative integer satisfying
the resulting bound. In particular, a small Sims rank and
large \(v\) force loss from the abelianization defect.

Set \(A=1-x-y\). The bound on \(D/n^2\) is

\[
D_*= \max\bigl(0,(x-S\lambda-A)_+^2-(X_1-lR/(2\lambda))_+^2\bigr).
\]

The sum of the quadratic terms other than \(X\), together with
the comparison and metadata allowance, is bounded after division
by \(n^2\) by

\[
E_2=(X_1Y+T^2)/2+X_1A-R^2-D_*+4/9+M .
\]

As in the earlier deep count,
\(M=((2N+4)(\lceil\log_2(N+1)\rceil+1)+4N+8)/N^2\)
bounds \((J(n)+2)/n^2\) for all \(n\ge N\).

The numerical bounds for \(\ell/n^2\) and
\((s^2u+\ell)/(sn^{3/2})\) are

\[
L=S\lambda\min(1,X_1+Y)+X_1\lambda^2/2-x^2/2,\qquad
H=SY+\lambda\min(1,X_1+Y)
  -(x^2-X_1\lambda^2)/(2S).
\]

The computation checks \(x^2-X_1\lambda^2\ge0\) before using \(H\).
For \(t>0\), bound \(X/n^2\) by \(nU_3+U_2\) as follows.

| Condition | \(U_3\) | \(U_2\) |
| --- | --- | --- |
| \(H\le0\) | \(0\) | \(\min(L,aH/\lambda-l^2y)\) |
| \(H>0,\ L\le0\) | \(\lambda H\min(T,(Y^2-V^2)/(2Y))\) | \(L\) |
| \(H>0,\ L>0\) | \(S\lambda(Y^2-V^2)/2+LT\) | \(0\) |

For the first row either maximize at \(B=1\) with no lower
constraint on \(B\), or use \(X\le(s^2u+\ell)B-s^2u\) and
\(B\ge t/s\). The second row maximizes over \(B-1\ge0\) with
\(C/u\le\min(t,(u^2-v^2)/(2u))\). The last row uses \(B\le t\).
For \(t=0\), both terms are zero.

The cubic deficit \(2/27-d^2u/(2n^3)\) is bounded below by

\[
F=2/27-X_1^2\min(Y,1-X_1)/2.
\]

The maximum occurs at \(X_1\le5/8\) since \(q^2\min(Y,1-q)\)
is increasing on \(0\le q\le5/8\). A second lower bound is
\(F_0+X_1^2\delta_*/(2n)\), where
\(F_0=2/27-X_1^2(1-X_1)/2\).
For this bound use \(u/n\le1-d/n-\delta_*/n\).
The same monotonicity holds because the computation checks
\(16\delta_*\le N\), so \(2(1-\delta_*/n)/3\ge5/8\).

It suffices that either \(F-U_3\ge0\) and \(N(F-U_3)\ge E_2+U_2\), or \(F_0-U_3\ge0\) and \(N(F_0-U_3)+X_1^2\delta_*/2\ge E_2+U_2\). The rational computation verifies these inequalities with rank and derived-order intervals of width \(1/80\), Sims rank intervals of width at most \(1/20\), and at most four bisections of a depth interval. It checks 29,628 class-two cells and 29,648 cells for positive depth. Run [`python3 -B low_rank_saturated_tail.py`](low_rank_saturated_tail.py) from this directory to print both cell counts.
