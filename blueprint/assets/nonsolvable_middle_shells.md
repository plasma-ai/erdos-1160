# The finite bridge for nonsolvable group counts

For every $102\le m\le330$, the cumulative nonsolvable count below
$2^m$ with odd part greater than 32 is less than $g(2^m)/128$.
For $57\le m\le330$ the same fraction bounds the nonsolvable
count with odd part 15. These comparisons use the finite table
of upper bounds for 2-groups, including the depth recurrence.
The [short-presentation comparison for odd part 21](nonsolvable_cofactor_twenty_one.md)
contributes less than $g(2^m)/256$ throughout $102\le m\le330$.
The three counts together are below $5g(2^m)/256$ on this range.

## Shell exponents for odd parts greater than 32

Write the group order as $2^a h$ with $h$ odd. A nonsolvable group
has $a\ge2$. Odd order gives solvability by Feit-Thompson.
If a Sylow 2-subgroup has order two then it is central in its
normalizer. Burnside's normal-complement theorem gives a normal
odd-order subgroup with quotient of order two, again making the
group solvable. The same argument applies to the nonsolvable
quotient $G/O_2(G)$.
[Burnside's normal-complement theorem, Cohn, Theorem 4.2](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/cohnalg3.pdf)

Put $B=\log_2 h$, $b=\lceil B\rceil$, and
$\rho=84/53<\log_2 3$. Write $U(a)$ for the shared upper exponent
on $g(2^a)$. The elementary rank bound $a\,2^{a^3/8}$ supplies
the small exponents and is used whenever it improves on the
finite table. [Finite kernel proof and computation](middle_solvable_shells.md)

For any group of order $2^a h$, the
[fixed-rank radical count and quotient census](all_group_moderate_odd_part.md#the-absolute-comparison)
give an upper exponent
$$
A(a,b)=\frac{a^3+b^3/\rho^2}{8}
 +\left(\frac56+\frac{\log_2(a+b)}{20}\right)(a+b)^2
 +\frac{17}{2}(a+b).
$$
Here $X=a+B$ is at most $a+b$, and the cubic term in the even
rank has been maximized at $d=a/2$. The coefficient $\rho$
in the odd part uses the same sharper rational bound as in
the quotient census.

For a second bound fix the Sylow 2-subgroup $S$ of $G$ and
the quotient $Q=G/O_2(G)$ of order $2^j h$. The
[fixed-Sylow encoding](all_group_moderate_odd_part.md#a-fixed-sylow-encoding)
bounds the number of extensions over this pair by
$$
2^{jd+(a-j)^2+(a-j)B+a\log_2(a+1)},
$$
where $d$ is the Frattini rank of $S$. In this encoding the
projection $S\to\operatorname{Syl}_2(Q)$ fixes the kernel
and the restriction of the outer action. Induction and
restriction along the odd index bound the lifted action
count as in the cited proof.

Replace $d$ by $a$ and $B$ by $b$. The number of possible
$Q$ for fixed $j,h$ is at most $2^{A(j,b)}$. By the
[2-core quotient bound](simple_order_balance.md),
$j\le 8B/5-3/2$ since $Q$ is nonsolvable. The earlier
normal-complement argument gives $j\ge2$. Thus the cost
after summing over $S,Q$ has upper exponent at most
$$
U(a)+\operatorname{bitlength}(j_*-1)
 +\max_{2\le j\le j_*}
\bigl(A(j,b)+ja+(a-j)^2+(a-j)b+a\log_2(a+1)\bigr),
\qquad
j_*=\min(a,\lfloor8b/5-3/2\rfloor).
$$
Use the smaller of this estimate and $A(a,b)$ for $b\le104$.
For larger $b$ the absolute estimate suffices.

Each shell $(a,b)$ contains $2^{b-2}$ odd parts, before
any restrictions on groups. If $2^a h\le2^m$ then $a+b\le m$.
The number of pairs $(a,b)$ in this triangle is less than
$m^2$. The [exact computation](nonsolvable_middle_shells.py) uses
$\operatorname{bitlength}(X^{64})/64$ as an upper bound on each
$\log_2 X$. For $102\le m\le330$ it verifies that the largest
shell exponent after the factor $2^{b-2}$, plus two times
the bit length of $m$, is below $J(m)-7$, where
$$
J(m)=\frac{2m^3}{27}-\frac{4m^2}{9}+\frac{2m}{9}-2.
$$
This bounds the total by $2^{J(m)-7}\le g(2^m)/128$. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

## Odd part 15 and the infinite tail

For odd part 15 the [short-presentation bound](nonsolvable_cofactor_fifteen.md)
already compares the extensions over a fixed kernel of order $2^n$.
Its inequality (1) bounds the combined weight for both quotients
by $2^{n^2/2+13n/4+4}$. Since both orders have $n+6\le m$, the
computation checks
$$
\max_{0\le n\le m-6}\bigl(U(n)+n^2/2+13n/4+4\bigr)
 +\operatorname{bitlength}(m)<J(m)-7
$$
for $57\le m\le330$.

The same short-presentation proof gives a uniform cost below
$3g(2^m)/128$ for $m\ge132$. Its small-kernel gap at 132
exceeds seven bits. The low-rank cost is at most
$4\cdot2^{-107}g(2^m)$. The high-rank cost is bounded by a
geometric series with first term $202\cdot2^{-25}g(2^m)$
and ratio below $3/4$, as checked in the computation. Each piece
is below $g(2^m)/128$.

For $m\ge328$, the [odd-parts-at-least-17 comparison](all_groups_odd_part_at_least_seventeen.md)
has four cost terms. The large odd parts cost at most
$g(2^m)/8$, and the small Sylow orders and the two
remaining rank ranges each cost at most $g(2^m)/32$.
Adding the improved odd-part-15 cost gives less than
$31g(2^m)/128<g(2^m)/4$ for all nonsolvable groups
in this infinite range.

From the directory containing the finite 2-group table, run

~~~sh
python3 -B nonsolvable_middle_shells.py
~~~
