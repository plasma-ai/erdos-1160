# The 2-part bound for alternating and sporadic simple groups

Write $x_2$ for the largest power of two dividing the positive integer
$x$, and $x_{2'}=x/x_2$. For each nonabelian alternating simple group $T$,
$$
2|T|_2|\operatorname{Out}(T)|_2\le |T|_{2'}^{11/10}.
$$
For each sporadic simple group and the Tits group the stronger bound
$2|T|_2|\operatorname{Out}(T)|_2\le |T|_{2'}$ holds. The leading factor
of two allows for permutations of repeated simple factors in a socle.

## Alternating groups

The outer automorphism group of $A_k$, for $k\ge5$, has order two
for $k\ne6$ and order four for $k=6$. For $A_5$ and $A_6$ the
pairs $(2|T|_2|\operatorname{Out}(T)|_2,|T|_{2'})$ are respectively
$(16,15)$ and $(64,45)$. Both satisfy $x^{10}\le y^{11}$ by
integer arithmetic.
[Lyons, Theorem 11.2](https://sites.math.rutgers.edu/~lyons/math555/nnotes.pdf#page=42) · [ATLAS, $A_5$](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A5/) · [ATLAS, $A_6$](https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A6/)

For $k\ge7$, the $v_2$ valuation of $k!$ is $k-s_2(k)$, where
$s_2(k)$ is the sum of the binary digits of $k$. Thus
$2|A_k|_2|\operatorname{Out}(A_k)|_2=2^{k-s_2(k)+1}\le2^k$.
The odd parts of $k!$ for $k=7,8,9,10$ are respectively
$315,315,2835,14175$, each exceeding $2^k$. For $k=11,12$, the
product of the odd factors alone is at least $3\cdot5\cdot7\cdot9\cdot11
=10395>2^k$. At each subsequent step from $k$ to $k+2$, the product
picks up an odd factor greater than four, which preserves the bound.

## Sporadic groups and the Tits group

The orders and outer orders in the [ATLAS group pages](https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/)
give the following exact data. The fourth column is $|T|_{2'}$.
The third column gives the 2-adic valuations of the outer orders.
[Lyons, Automorphism groups of sporadic groups](https://arxiv.org/abs/1106.3760) · [ATLAS, Tits group](https://brauer.maths.qmul.ac.uk/Atlas/v3/exc/TF42/)

| $T$ | $v_2(|T|)$ | $v_2(|\operatorname{Out}(T)|)$ | $|T|_{2'}$ |
| --- | ---: | ---: | ---: |
| $M_{11}$ | 4 | 0 | 495 |
| $M_{12}$ | 6 | 1 | 1485 |
| $M_{22}$ | 7 | 1 | 3465 |
| $M_{23}$ | 7 | 0 | 79695 |
| $M_{24}$ | 10 | 0 | 239085 |
| $\mathrm{HS}$ | 9 | 1 | 86625 |
| $J_2$ | 7 | 1 | 4725 |
| $\mathrm{Co}_1$ | 21 | 0 | 1982582476875 |
| $\mathrm{Co}_2$ | 18 | 0 | 161382375 |
| $\mathrm{Co}_3$ | 10 | 0 | 484147125 |
| $\mathrm{McL}$ | 7 | 1 | 7016625 |
| $\mathrm{Suz}$ | 13 | 1 | 54729675 |
| $\mathrm{He}$ | 10 | 1 | 3935925 |
| $\mathrm{HN}$ | 14 | 1 | 16664484375 |
| $\mathrm{Th}$ | 15 | 0 | 2769346432125 |
| $\mathrm{Fi}_{22}$ | 17 | 1 | 492567075 |
| $\mathrm{Fi}_{23}$ | 18 | 0 | 15600091832325 |
| $\mathrm{Fi}_{24}'$ | 21 | 1 | 598528723330813275 |
| $\mathrm{B}$ | 41 | 0 | 1889375872099856765625 |
| $\mathrm{M}$ | 46 | 0 | 11482618231106483731969943632999939453125 |
| $J_1$ | 3 | 0 | 21945 |
| $\mathrm{O'N}$ | 9 | 1 | 900030285 |
| $J_3$ | 7 | 1 | 392445 |
| $\mathrm{Ru}$ | 14 | 0 | 8906625 |
| $J_4$ | 21 | 0 | 41377816699065 |
| $\mathrm{Ly}$ | 8 | 0 | 202207730484375 |
| ${}^2F_4(2)'$ | 11 | 1 | 8775 |

In every row with entries $(v,u,h)$, exact integer arithmetic gives
$2^{v+u+1}<h$. The largest ratio is $8192/8775$ for the Tits group.
