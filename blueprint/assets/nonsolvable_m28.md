# Nonsolvable subtotals at exponents 28 through 32

For each $28\le m\le32$, the number of nonsolvable groups of order
below $2^m$ is less than $H_m/32$, where $H_m$ is the largest Higman
class-two lower bound for $g(2^m)$.

The [integer computation](nonsolvable_m28.py) bounds the number of
nonsolvable groups of order below $2^{28}$ by $2^{1175}$. The
subtotal is less than $2^{-114}$ times the Higman lower bound
with quotient dimension eighteen and Frattini dimension ten.
It therefore bounds the nonsolvable contribution from the upper
half of the comparison interval as well.

A nonsolvable group has a nonabelian simple composition factor.
The odd-order theorem and Burnside's two-prime theorem give odd
part at least 15. A group with a Sylow 2-subgroup of order two
has a normal odd-order complement by Burnside's normal-complement
theorem, so the even part of a nonsolvable order is at least four.
The six rows of the computation cover all these orders. The numerical upper
exponents in the table are for $m=28$.

| Odd part | Upper exponent | Method |
| --- | ---: | --- |
| 15 | 1044 | [Cofactor-fifteen upper bound](nonsolvable_cofactor_fifteen_m27.md) |
| 21 | 819 | [Marked presentations](nonsolvable_cofactor_twenty_one.md) |
| 45 | 1166 | [Marked presentations and inversion pairs](nonsolvable_cofactor_forty_five.md) |
| 63 | 1037 | [Marked presentations](cofactor_sixty_three.md) |
| Other odd parts below 1024 | 1166 | [Small odd-part quotient census](nonsolvable_small_odd_shells.md) |
| Odd parts above 1024 | 1175 | [Finite shell census](nonsolvable_large_shells_tighter.md) |

For odd parts 21, 45, and 63 the presentations and action weights
count groups over a fixed normal 2-kernel. Every marked quotient in
these branches has order greater than $2^7$, so its ceiling logarithm
$b$ is at least eight. Sum above kernels satisfying $n+b\le m$.
At rank $d$ use the smaller of the elementary bound $2^{nd(n-d)/2}$
and the pure-order cap from the
[cofactor-fifteen proof](nonsolvable_cofactor_fifteen_m27.md).
For $n\le20$, this cap is $2^{579}$ by direct-factor cancellation
and the injection $P\mapsto P\times C_3$ at $n=20$. The marked
branches have $n\le24$ throughout this comparison.

For other odd parts below 1024, use the fixed-Sylow count and the
finite quotient census, omitting the four marked-presentation
rows. There are 55 remaining odd parts with compatible quotients.
In the fixed-Sylow count take the smaller of the existing kernel
exponents and those furnished by the proved cofactor-three
comparisons. For $n\le24$, use the pure-order caps above. At
$n=25$, the injection into groups of order $3\cdot2^{25}$ and
the [exponent-27 comparison](order_134217728.md) give the cap
$H_{27}/32$.

The larger odd parts use the sharper absolute and fixed-Sylow
shell bounds. Each shell at ceiling logarithmic odd part $b$
contains at most $2^{b-2}$ odd orders per even exponent. The
allowed shell coordinates satisfy $a+b\le m$.

The callable `bound(m)` returns the exact integer upper bound and
checks it against $H_m/32$. Its default exponent is 28, where it
also checks the stronger bound and the six component estimates.

```sh
python3 -B nonsolvable_m28.py 28 29 30 31 32
```
