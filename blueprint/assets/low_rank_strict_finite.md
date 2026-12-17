# Finite strictly nonsaturated bounds for low Frattini ranks

Let \(W(P)=2^{d^2/2+d(n-d)+13}\) for a 2-group of order \(2^n\) and
Frattini rank \(d\). The [integer computation](low_rank_strict_finite_both.cpp) verifies
\[
\sum_{[P]} W(P)<2^{J(n+3)-n},\qquad
J(a)=2a^3/27-4a^2/9+2a/9-2,
\]
for \(95\le n\le264\). The sum is over nonabelian groups with \(d\le5n/8\)
and \(h\le M<\binom h2\), where \(s=h+1\) is the Sims rank and \(M=r_2\).
The computation also bounds the sum with weight \(2^{n+1}\) by
\(2^{J(n+2)-n}\). It applies the smaller per-rank target after
subtracting the relevant weight. These data and the existing \(n\ge265\) proof use the same conventions.
[Li and Qiao, Sections 2, 5, 6, 8, 9, 13 and 14](https://arxiv.org/html/2610.14509v3)

## Leading maps and lifted relations

Fix the recorded Sims data. The defining weight-two wedges map to the
prescribed second-layer basis, so the dual image \(A\) determines the map.
The [tail proof](low_rank_strict_nonsaturation.md) bounds the number of
\(M\)-dimensional hollowing spaces in dimension \(C_d=\binom d2\) using
independent forms of rank at most \(2a\). The unrestricted Gaussian bound
\(2^{M(C_d-M)+2}\) is also available.

For gap \(\ell=\binom h2-M\) at most three, take \(a=h-2\). Use the
minimum dimension \(q_0\) from the tail proof for the span of low-rank
forms. Stratify by its dimension \(q\) below \(\min(M,h+2)\). If the
rank-two forms in that span generate a space of dimension \(r\), the
Grassmannian coverage is at most
\[
1.72\,2^{-\ell}+(2^r-1)3\,2^{-h}+(2^q-2^r)3\,2^{-(2h-3)}.
\]
Choose the smallest \(r\) for which this expression is at least one.
Choose \(r\) independent rank-two forms and extend these to \(q\)
independent low-rank forms, then count completions to \(A\) by the
Gaussian formula. The last stratum only requires \(\min(M,h+2)\)
independent low-rank forms. Add the rounded logarithm of the number of
strata. If the rank-variety estimate's cutoff exceeds half the ambient
dimension, use the unrestricted count. Denote the resulting map exponent
by \(N_2\), also using the further bounds below.

The recorded flag satisfies
\[
d_{k-1}\ge \max\{0,k-2,\binom{k-1}2-\binom s2+M\}.
\]
The positive flag increments give the second term. Later basis wedges
give the third because their total number is at most
\(\binom s2-\binom{k-1}2\). Write \(F\) for the sum of these lower bounds.
The number of selected source-weight-two relations is at most \(sM-F\).
With \(w=n-d-M\), the map and lift estimate is therefore
\[
N_2+(C_d+sM-F)w+sw^2/2+d(n-d)+(n-d)^2/2.
\]

## Exact breadth optimization

Put \(u=\log_2|P'|\), \(t=\log_2|\gamma_3(P)|\), \(\delta=n-d-u\), and
\(e=u-t-M\). Enumerate \(0\le\delta\le n-d-M\) and
\(0\le e\le\min(u-M,\binom\delta2)\), by Lemma 6.1. The equations in
the tail proof give the joint exponent before the breadth and map
adjustments as
\[
E_0=(d^2+d)u/2-M^2-e+\binom t2+(d-1)\delta.
\]
The computation first tries the [coarse breadth maximum](low_rank_saturated.md#fixed-data-estimates)
and its multiplicity saving. The same raw breadth calculation applies
to these profiles. Both propositions used for the multiplicity argument
cover every nonabelian group. When \(2\delta\le d-s\), sharpen that saving
by using \(d+z_0-sM\) in place of \(2d-s-sM\), where
\(z_0=\max(0,d-s-\delta)\). In fact \(-z^2+kz\) decreases on
\(z\ge z_0\) for every \(0\le k\le d-s\) in this case. Use raw estimates
whenever the saving is smaller than the cost of summing over the two
multiplicity dimensions and the additive constant.

For a remaining profile use (78), (86), and (87) directly. Set
\(C=\binom{d-s}2\). A state with current layer size \(x=s_i\) and later
size sum \(R\) runs over the next layer size
\(1\le y\le\min(R,sx)\). Its breadth parameter satisfies
\(\lceil y/s\rceil\le b\le\min(x,y)\). Replacing \(r_i\) by \(x\)
for \(i\ge3\) allows the transition cost
\[
sx(R-y)+b\{s(x+y-b+1)-C\}.
\]
Add the optimal cost from state \((y,R-y)\), with base cost zero for
\(R=0\). The cost is quadratic in \(b\), so rounding the vertex to its
adjacent integers and clipping to the breadth interval gives the maximum.
The first transition uses \(x=M+e\) for feasibility, \(M\) in place of
\(x\) in the breadth expression, and \(sM-F\) in place of \(sx\) in the
first term. Proposition 5.10 counts the selected weight-two relations
exactly, which gives this last replacement. Add the map adjustment
\(\min(0,N_2-(C_d-M)M+Cb)\) on this transition. When \(t=0\), use this
adjustment with \(b=0\). The computation takes the better of this bound or the
raw breadth bound with the multiplicity saving. Each accounts for the
same leading coefficients, so their savings are used separately.

## Many rank-two forms on a line

Write \(M=h+j\). If \(h-j\ge13\), the hollowing space \(A\) contains
an \(h\)-dimensional space of forms with a common exterior factor.
To see this, let \(S\) be its set of rank-two forms. All remaining
nonzero forms collectively cover at most \(24\,2^{j-h}\) of the
Grassmannian, using \(3\,2^{-(2h-3)}\) for each of them. Hence
\(|S|\ge 2^h/4\), since each form in \(S\) covers at most \(3\,2^{-h}\).

For \(a\in A\setminus(S\cup\{0\})\), the intersection
\(S\cap(S+a)\) has at most 35 elements. A sum of two rank-two forms
has rank at most four. In the rank-four case their two support planes
are complementary in its four-dimensional support, and the first
plane determines its form over \(\mathbb F_2\). There are 35 planes
in dimension four. Since
\(\sum_{a\in A}|S\cap(S+a)|=|S|^2\), some form in \(S\) has at
least \(|S|-1-140\,2^j\) rank-two neighbors under addition, after
excluding the diagonal pair. Their support planes meet its plane.
One of its three lines therefore lies in the supports of at least
\((|S|-1-140\,2^j)/3\ge 2^h/16\) forms in \(S\). Let \(T\) contain
all forms in \(S\) through this line. Each form of \(S\setminus T\)
meets at most three of those support planes, one for each line of its
own support.
The number of ordered pairs of forms with disjoint supports is at most
\(35\,2^{h+j}\), again by the rank-four sum bound. Since
\(|T|-3\ge2^h/17\), it follows that \(|S\setminus T|\le298\,2^j\).

If the support span of \(T\) has dimension at most \(h\), at least a
quarter of the \((d-h)\)-spaces avoid it. Extend the span to dimension
\(h\) and count its complements to get this fraction. The annihilator
of an \(h\)-space is one of these \((d-h)\)-spaces. It meets a
rank-two support plane exactly when the associated form vanishes on
that \(h\)-space. The forms outside \(T\) cover at most
\((24+3\cdot298)2^{j-h}<1/4\), contradicting that \(A\) is hollowing.
The support span therefore has dimension at least \(h+1\), which gives
the claimed \(h\)-dimensional common-factor space. Count its common
line, its \(h\)-space in dimension \(d-1\), and the completion to \(A\)
using Gaussian coefficients.

For \(s=d\), rank-two forms cover three hyperplanes each and higher
ranks cover none, so \(|S|\ge(2^d-1)/3\). This gives at least
\(2^{(d-2)(d-3)+(d-4)}\) ordered independent \((d-1)\)-tuples in \(S\)
by choosing the forms one at a time. There are at most \(2^{2d-2}\)
rank-two forms in the ambient space. Divide the count of tuples and
Gaussian completions by the lower bound on tuples per hollowing space
to get exponent \(d^2+(M-d+1)(C_d-M)+2\).

When also \(M=d-1\) and \(d\ge8\), every \(a\in A\) has
\(|S\cap(S+a)|\ge2|S|-2^{d-1}>35\), so every nonzero form has rank
two. Their support planes intersect pairwise. Such a family shares a
line or is contained in a 3-space. Indeed two distinct planes span a
3-space and meet in a line. A third plane omitting that line lies in
the 3-space, and a plane outside the 3-space meeting the first two
would miss the third. The 3-space option gives dimension at most
three. Hence \(A\) consists of the forms through one line, with at
most \(2^d-1\) choices.

## Summing the profiles

Allocate one half of the target to ranks already covered by the
elementary rank bound \(2^{nd(n-d)/2}\). Allocate one quarter each to
the global metadata bound and to the remaining profiles with a
profile-specific metadata bound. Round the global cost
\((2n+2)\log_2 n+4n-1\) upwards using the integer bit length of \(n^8-1\).
For a fixed \((d,h,M,\delta,e)\), the two relative order arrays have at
most \(\binom{d+\delta-1}{\delta}\binom{M+e-1}{e}\) choices. The
positive flag increments have at most \(\binom{M-1}{h-1}\) choices.
Their auxiliary function has at most \(h!h^{M-h}\) choices because
each nonempty flag step has one required choice from its predecessor
indices. The deeper recorded choices and breadth have at most
\(2^{3t-2}(s\max(M,t))^t\) possibilities for \(t>0\), by the same
composition count as in the saturated finite estimate. For \(t=0\)
these data have one choice. There are at most \((n+1)^5\) profiles.
Round the costs up and check each of the two metadata budgets.

The computation scales exponent comparisons by 54 and uses integer
arithmetic throughout. Run from the directory containing this file.

```sh
c++ -std=c++17 -O3 low_rank_strict_finite_both.cpp -o ./low_rank_strict_finite
./low_rank_strict_finite 95 264
```
