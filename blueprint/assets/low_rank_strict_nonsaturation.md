# Weighted count of strictly nonsaturated kernels of low rank

Let $P$ be a 2-group of order $2^n$ and Frattini rank $d$. Put
$W(P)=2^{d^2/2+d(n-d)+13}$ and $J(m)=2m^3/27-4m^2/9+2m/9-2$.
For every $n\ge265$,
$$
\sum_{[P]} W(P)\le 2^{-n+J(n+3)},
$$
where the sum is over nonabelian isomorphism classes with
$d\le5n/8$ and strict nonsaturation. Write $d=r_1$, $M=r_2$ and
$h=s-1$ in the parameters of Li and Qiao, so strict nonsaturation
is $h\le M<\binom h2$.
[Li and Qiao, Sections 2, 5, 6, 8, 9 and 11](https://arxiv.org/html/2610.14509v3)

## Recording costs

Put $N=265$ and $x=d/n$. The cost of the recorded Sims data and core
breadth sequence is at most $(2n+2)\log_2 n+4n-1$, from Proposition
2.5 and equation (81). Since $\log_2 n/n$ decreases for $n\ge N$
and $N^{10}<2^{81}$, this cost is at most $\mu n^2$, where
$$
\mu=(2+2/N)\frac{81}{10N}+\frac4N.
$$
The logarithm of the weight is $n^2(x-x^2/2)+13$. Thus the desired
bound holds if the kernel count exponent, including its data cost,
is at most
$$
\frac{2n^3}{27}+(2/9-x+x^2/2)n^2-\frac{13n}{9}-\frac{49}3.
$$
In the computation $T=2/9-13/(9N)-49/(3N^2)$ is a lower bound for the
$x$-independent normalized quadratic allowance beyond the leading
cubic term. The [rational interval computation](low_rank_strict_nonsaturation.py)
checks the estimates over the full range.

## A fixed-width map bound

Let $C_d=\binom d2$ and $w=n-d-M$. The dual image of the leading commutator map determines the map once the recorded Sims data are fixed, because the recorded wedge vectors defining the second-layer generators map to the standard basis. Thus a map is counted by one $M$-dimensional hollowing subspace of $\operatorname{Alt}(\mathbb F_2^d)$.

For a low-rank cutoff $2a$, the fraction of $h$-spaces isotropic for a form of rank $2a$ is at most $3\cdot2^{-\kappa_h(a)}$ for $a<h-1$, where
$\kappa_h(a)=ah-a(a+1)/2$. In the symplectic quotient every
isotropic subspace lies in a Lagrangian. The number of Lagrangians
is $\prod_{i=1}^a(2^i+1)<3\cdot2^{a(a+1)/2}$ by the usual
nonzero-vector recursion. Its preimage has codimension $a$, and
the Gaussian ratio bounds the fraction of $h$-spaces in it by
$2^{-ah}$. At rank two the exact Lagrangian count is three, giving
$3\cdot2^{-h}$. For ranks at least $2(h-1)$ use the saturated bound
$1.72\cdot2^{-\binom h2}$ from Lemma 8.2. In particular, each nonzero
form covers at most $3\cdot2^{-h}$ of the Grassmannian.
[Li and Qiao, Lemma 8.2](https://arxiv.org/html/2610.14509v3#S8.Thmtheorem2)

Let $\ell=\binom h2-M$. If $\ell=1,2,3$, choose $a=h-2$. The high-rank forms cover less than $1.72\,2^{-\ell}$ of the Grassmannian. The span of low-rank forms has dimension at least $q=h-4,h-2,h-1$, respectively. This follows by adding that high-rank coverage to the bound $3\cdot2^{q-1-h}$ that would apply if the low span had dimension below $q$. If $\ell\ge4$, choose the least $a\in[1,h-2]$ with $\kappa_h(a+1)\ge M+4$. The high-rank coverage is at most $3/16$, giving $q=h-1$ by the same argument.

Choose $q$ independent low-rank forms. By [Lemma 2.7(ii)](https://arxiv.org/html/2610.14509v3#S2.Thmtheorem7) each has at most $2^{a(2d-2a-1)+5}$ choices when $a\le d/2$. The remaining subspace choices, once the span of those forms is fixed, are at most

$${C_d-q\brack M-q}_2\le 2^{(M-q)(C_d-M)+2}.$$

In the small Sims-rank computations $d\ge n/2$ and $h<19$, so $a<d/2$. This gives an explicit exponent for the map count. The selected indices
are those of Proposition 2.4. The lifts of weight-one commutator residues
cost at most $C_dw$. There are at most
$\sum_{k=1}^s(M-d_{k-1})\le sM-h(h-1)/2$ selected weight-two
relations, each with at most $w$ free bits. Here $d_{k-1}\ge k-2$
for $k\ge2$ by the positive flag increments. The higher
relations cost at most $s\sum_{i\ge3}r_i m_{i+1}\le s w^2/2$.
[Li and Qiao, Proposition 2.4](https://arxiv.org/html/2610.14509v3#S2.Thmtheorem4)

The commutator exponent is consequently at most

$$ (n-d-q)C_d -(M-q)M+q[a(2d-2a-1)+5]+2+[(h+1)M-h(h-1)/2]w+(h+1)w^2/2.$$

After dividing by $n^2$, this is $nx^2(1-x)/2+B(x)+C(x)/n+D/n^2$, where

$$\begin{aligned}
B(x)&=((h+1)(1-x)^2-x(1-x)-q x^2)/2,\\
C(x)&=q x/2-h(h-1)(1-x)/2+2qa x,\\
D&=-(h+3)M^2/2+h(h-1)M/2+qM-q a(2a+1)+5q+2.
\end{aligned}$$

The power-array exponent is at most $(1-x^2)n^2/2$. In Theorem 3.1 the weight-one cost is at most $d(n-d)$. In the higher layers, the sum of deeper blocks and same-layer choices is at most $(n-d)^2/2$, using $r_i\le s_i$ and $(r_i-1)(s_i-r_i)\le s_i^2/4$. After adding the weight $W(P)$ and the data cost, the normalized expense beyond the displayed commutator exponent is at most $1/2+x-x^2+\mu$, apart from the constant 13 already included in the target.

## The breadth alternative for small $h$

Put $u=\log_2|P'|$, $t=\log_2|\gamma_3(P)|$, $\delta=n-d-u$, and $e=u-t-M$. From (55) and the power array count, the joint exponent is at most

$$\frac12(d^2u+du)-M^2-e+\binom t2+(d-1)\delta+X.$$

Indeed the weight-one and weight-two power costs are at most $du+(d-1)\delta$ and $Mt+(M-1)e$. The higher power costs sum to at most $\binom t2$, because $r_i m_{i+1}\le s_i m_{i+1}$ and $(r_i-1)(s_i-r_i)\le\binom{s_i}2$. After adding the commutator term, $-Mu+Mt+(M-1)e=-M^2-e$.

Let $b$ denote the breadth sum and $b_2$ its first term. In (78), whenever $b_i>0$ the factor $r_i+s_{i+1}-b_i+1$ is at most $u$. Apply the second bound in (82) to obtain

$$X\le (s^2u+su-\binom{d-s}2)b-s^2u b_2.$$

For $x\in[L,U]$, the coefficient of $b$, divided by $n^2$, is at most

$$Z=(s^2+s)(1-L)/N-(L-s/N)(L-(s+1)/N)/2.$$

The relevant factors in the product are positive, since $d\ge n/2$ and $h<19$. When $Z\le0$, use $b\ge t/s$ to bound the depth cost by $p(z)=z^2/2+(ZN/s)z$ with $z=t/n$. This polynomial is convex, so the maximum on an interval occurs at an endpoint.

If $\delta\ge1$, use $0\le z\le1-L$ and keep the loss $-d^2\delta/2+(d-1)\delta$. Divided by $n^2$ it is at most $-L^2/2+U/N$. If $\delta=0$, Lemma 6.1 gives $e=0$, hence $t=n-d-M$. In this case $z\in[\max(0,1-U-M/N),1-L]$. When the left endpoint is positive, $b_2\ge1$. Thus there is an additional saving of at least $s^2(1-U)/n$ in the normalized exponent. Write $A(x)=2/27-x^2(1-x)/2$. If $N^2A(U)\ge s^2(1-U)$, include the saving at $n=N$ because $n A(U)+s^2(1-U)/n$ increases for $n\ge N$. The computation checks both defect cases. It uses $(3/2)U-U^2+\mu$ for the remaining normalized quadratic cost after adding $W(P)$, since $du/(2n^2)\le x(1-x)/2$.

## Large $h$ and the interval checks

For $x\le1/2$, the estimate following [equation (129)](https://arxiv.org/html/2610.14509v3#S11.E129) gives a cubic deficit at least $5n^3/432$. The ordinary map error relative to $(M-h)C_d$ is at most
$2d^2+4dM+16n\le(4x-2x^2)n^2+16n$. To obtain this bound uniformly
in $h$, select a cutoff at gap four by the same Lagrangian count.
The low-rank forms cover more than one eighth of the Grassmannian,
so their span has dimension at least $h-4$. In the near case
$\ell\le3$, the cutoff satisfies $ha=h(h-2)=2M+2\ell-h\le2M+8$.
In the far case $ha\le2M+8$ follows by minimality and
$\kappa_h(a)\ge ah/2$ when $a>1$, and by $h\le M$ when $a=1$. By Lemma 2.7(ii) with $\rho=\min(a,\lfloor d/2\rfloor)$, as in [equation (106)](https://arxiv.org/html/2610.14509v3#S9.E106), each of the $h-4$ selected low-rank forms has at most $2^{2ad+5}$ choices. Charging $C_d$ bits per remaining basis form gives a total cost of
at most $(M-h)C_d+4C_d+4Md+16d+5M$. This gives the stated error.
Relative to the leading lift terms, the residual is at most
$(M+h/2)w+w^2/2\le(3/2)Mw+w^2/2$. Its maximum over $M+w=n-d$
gives the lift error $(9/16)(1-x)^2n^2$. The same errors apply to all $h$ when $x\ge1/2$. There, for $h\ge19$, (129) gives the additional deficit $h(x-1/2)n^2$ beyond $A(x)n^3$. The computation proves the inequalities over each cell using monotonic upper bounds at its endpoints.

For smaller $h$, apply the fixed-width map bound or the breadth alternative for each $h\le M<\binom h2$. On a rank interval $[L,U]\subseteq[1/2,5/8]$, take $A(x)\ge A(U)$, bound $B(x)$ term by term at the favorable endpoint, and take $C(x)\le C(U)$. The maximum of $C(U)p+Dp^2$ for $0\le p\le1/N$ occurs at an endpoint or its unique interior maximum. These bounds hold for every $n\ge N$. Hence the interval computation covers the whole range. Because each recorded choice has its own fixed-data bound, the common data allowance covers their sum.
