# The cumulative odd-part-25 comparison

For every $29\le m\le64$, the total number of groups of orders $25\cdot2^a$
below $2^m$ is less than $2^{J(m)}/2^{189}$. Here $J(m)$ is the Higman
lower exponent.

Every group of order $25\cdot2^a$ is solvable by Burnside's two-prime
theorem. For $P=O_2(G)$, the Fitting subgroup $A$ of $G/P$ is a
nontrivial 5-group. It cannot have order five: the quotient by $A$
would have order divisible by five and embed in $\operatorname{Aut}(C_5)$,
of order four. Thus $A$ is $C_{25}$ or $C_5^2$. The quotient over $A$
embeds as a 2-subgroup $T$ in its automorphism group. Use the
[prime-square census](prime_square_odd_parts_m25.md)
for the possible subgroups $T$ and the associated presentations.

Use the [Sylow coset action count](cofactors_15_45.py)
with kernel exponent $n$ and rank $d$. Let $f$ and $t=d-f$ be
the $A$-fixed and moving ranks in the binary Frattini quotient.
The nontrivial simple degrees $r_i$ are four or twenty. This follows
from the orders of two modulo five and twenty-five, and for $C_5^2$
every nontrivial character has order five. Thus $t$ is a multiple
of four, and with multiplicities $s_i$ the moving centralizer has
order at most $2^{\sum_i r_i s_i^2}\le2^{t^2/4}$. A compatible
moving action of a prescribed element of $T$ is in a coset of
this centralizer. On the fixed space of rank $f$, the number of
choices is the unipotent count with order dividing the order of
that generator. The computation sums the exact general linear conjugacy
class sizes for the allowed Jordan types.

At most $f+t/4$ generators are needed as a module for $A$.
This bounds the choices of each lifted automorphism through its
values on these generators. Each quotient relator has at most
$2^{f+n-d}$ lifts, as in the Sylow coset bound. Multiplying these
counts and maximizing over $t$ gives the marked extension bound
used in the [program](prime_square_twenty_five_bridge.py).
It also counts the case where $A$ acts trivially using the
normal odd Sylow bound from the same source.

The largest admissible Sylow exponent is $a=m-5$. For each fixed
smaller exponent, taking direct products with copies of $C_2$ maps
its types injectively into the group types of the largest order by
[direct factor cancellation](order_4096.md).
Multiply the largest-order bound by $m-4$ to include all
$a=0,\ldots,m-5$. The computation uses the common finite rank table with
exponents rounded upward and compares by cross multiplication.

```sh
python3 -B prime_square_twenty_five_bridge.py
```
