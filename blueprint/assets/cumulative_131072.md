# The cumulative group-count comparison through m=17

Write $g(n)$ for the number of isomorphism classes of groups of order $n$.
For every integer $7\le m\le17$,
$$
\sum_{1\le n<2^m}g(n)<g(2^m).
$$
This verifies the proposed starting range of Question 22.18 of Blackburn,
Neumann and Venkataraman through $m=17$.
[Erdős Problem 1160](https://www.erdosproblems.com/1160)

## Reserving a disjoint family of groups

Taking the direct product with $C_2$ injects the isomorphism classes
of order $2^{m-1}$ into those of order $2^m$ by
[direct-factor cancellation](order_4096.md). Each group in this image
has a central involution outside its Frattini subgroup.

In the Higman construction let $d+w=m$ and take an elementary abelian
quotient of dimension $d$ by a central elementary abelian Frattini
subgroup of dimension $w$. The squares and commutators give a
surjective linear map from the vector space of dimension
$D=\binom{d+1}{2}$ to the Frattini subgroup.
Fix a nonzero vector $v$ in the quotient. In a basis starting with $v$,
the square of its lift and the commutators of the lift with the other
$d-1$ lifts are $d$ separate coordinates of the map. They are independent
of the choice of lifts because the Frattini subgroup is central and
elementary abelian. If an involution above $v$ is central, all $d$
coordinates are zero. There are at most $2^{w(D-d)}$ maps meeting these
constraints, even if surjectivity is dropped.

Discard all maps with a central involution outside the Frattini subgroup
by summing this bound over the $2^d-1$ possible $v$. The remaining maps
give groups outside the direct-product image. At most
$|\mathrm{GL}(d,2)||\mathrm{GL}(w,2)|$ maps describe the same group,
by base change on the quotient and the Frattini subgroup. The number of
groups available in addition to the direct-product image is therefore
at least
$$
\frac{\displaystyle\prod_{i=0}^{w-1}(2^D-2^i)-(2^d-1)2^{w(D-d)}}
{|\mathrm{GL}(d,2)||\mathrm{GL}(w,2)|}.
$$

## Cumulative bounds

For $7\le m\le10$ use the exact group counts. At $m=11$
the exact sum below order 2048 is $49{,}910{,}538{,}480$, and the
Higman lower bound with $(d,w)=(7,4)$ exceeds it.
[Horn's group-count data](https://groups.quendi.de/gap/grps.json) ·
[Earlier cumulative proof at $m=11$](https://www.erdosproblemaday.com/day/1160-group-count-m11)

For $12\le m\le17$ the [program](cumulative_131072.py) adds the explicit
bounds for all nonpowers of two. At 3072 it uses the sharper
[order 4096 proof](order_4096.md). The $m=16$ comparison uses a sharper
[bound at order 57344](upper_half_65536.md#order-57344) from the action
on the seven Sylow cosets. By repeated $C_2$ cancellation, each of the
$m-1$ powers of two smaller than $2^{m-1}$ contributes at most
$g(2^{m-2})$. Use the exact count at 1024 and the rank bounds for the
larger orders. The computation compares the total with the disjoint-family
lower bound using integers. The direct-product image supplies the
contribution of $g(2^{m-1})$.

At $m=17$ the sum with order 65536 excluded is at most
$4374814715028443673876466554134367165185133067211698733230602926277414803$.
The disjoint family has at least
$10423047439094110249360389886839480788940196436377208789692349266103489614$
isomorphism classes. The [next comparison](cumulative_262144.md) treats $m=18$.
