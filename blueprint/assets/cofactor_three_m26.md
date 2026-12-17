# Odd part three in the exponent-26 comparison

The only order with odd part three in $(2^{25},2^{26}]$ is
$3\cdot2^{24}$. Its number of groups is below one hundred twenty-eighth of the
Higman lower bound with parameters $(17,9)$. The
[integer computation](cofactor_three_m26.py) checks this comparison.

If neither Sylow subgroup is normal, the action on the three Sylow
2-subgroups gives an $S_3$ quotient. Use the established whole-layer
count for a kernel of order $2^{23}$, with upper exponent $959.438273$.
The normal Sylow cases have the same weight $2^d+|\mathrm{GL}(d,2)|_3$
per rank-$d$ kernel as in the [exponent-25 calculation](cofactor_three_m25.md).
Rank one is cyclic. For ranks two through eight, quotient by a central
involution in the Frattini subgroup and use the corresponding order
$2^{23}$ rank bound with the maximum lift exponent. The largest of
the first eight contributions has exponent $995.654165$.

The rank-specific arguments for the other cases are in the notes for
[rank nine](normal_rank_nine_m26.md),
[rank twelve](normal_rank_twelve_m26.md),
[rank thirteen](normal_rank_thirteen_m26.md), and
[ranks fourteen through twenty-four](normal_high_rank_m26.md).

## Ranks ten and eleven

Let $(n,k,c,f)$ denote the order exponent, derived order exponent,
nilpotency class, and rank of $P'/\gamma_3(P)$ for a rank-$d$ kernel.
Write $s=n-d-k$ for the excess of the order exponent of the
abelianization over its rank. Quotient steps through central
involutions in the last lower central term preserve $s$. For $s\le1$
all lower central factors of index at least two are elementary abelian.
This follows from the abelianization having at most one cyclic factor
of order greater than two and from multilinearity of the graded bracket.

For $s=1$, count the groups directly at $n=24$ by removing the whole
last lower central layer, recursively down to class two. If the layer
has width $w$, the preceding group has order exponent $n-w$, derived
order exponent $k-w$, and class $c-1$. The first layer rank stays fixed
when the quotient has class at least two. Each such central extension
is counted by a $w$-space in $H^2(P/\gamma_c(P),\mathbb F_2)$, since the
kernel lies in the Frattini subgroup and its transgression is injective.
This gives a Gaussian factor for each layer. The class-two extension
of $P/P'$ by its elementary derived group is counted by a Gaussian
subspace in dimension $\binom{d+1}{2}$. When used as the preceding
group at class three, its count takes the stronger Jacobi restriction
from the exponent-25 calculation. These recursions are in
[`normal_class_three_m26.py`](normal_class_three_m26.py).

For $s=0$ or $s\ge2$, take the chain of central involution quotients
down to order exponent $d+10$ or the first abelian group. For $s=0$,
stop also at the last class-three group on the corresponding chain
of lifts, if there is one. Its possible profiles have $d+10\le n\le24$.
As above, the Jacobi restriction on the class-two quotient and the
Gaussian third-layer count bound such seeds directly. The
[rectangular action count](class_three_rank_action_m26.md) gives a
second bound when the third layer has width at least three. Use the
minimum of these bounds and, where applicable, the order-$2^{d+10}$
refined seed bound.

For $s=0$, group consecutive lifts ending in a fixed class into one
central extension. The kernel of this block is contained in the last
lower central term of the top group of the block. Indeed, each
involution quotient was chosen in the successive image of this term
until the class decreases, at which point the entire term has been
removed. That term is central and elementary abelian. The grouped
extension of width $w$ is therefore counted by at most the Gaussian
number of $w$-spaces in the second cohomology of the group at the
start of the block. When the chain starts at order $2^{d+10}$ the
first block may preserve class, and every later block raises class by
one. When the chain starts at a class-three stop, the first nonempty
block must raise class to four. The
[grouped lift computation](normal_elementary_lifts_m26.py) sums over the
possible widths and class changes.

For $s\ge2$, use single-step derived lifts. The exponent at each step
is the corresponding cohomology dimension bound from exponent 25.
When $s=2$, $c\ge3$, and $f=1$, also cap this dimension by
$\binom{d+1}{2}+k+1$ using the [cyclic first-layer bound](rank_one_slack_two.md).
The seed profile $(d+10,8,3,2)$ uses the
[direct slack-two count](rank_two_slack_two_m26.md).
For all other order-$2^{d+10}$ seeds with $s\ne1$ that are not
class-three stops, multiply the refined Frattini-1024 count by the
maximum of the permitted continuation counts. This bounds all those
groups with a single seed budget. Abelian stops at larger orders
have explicit abelian counts and use the single-step recurrence.

The weighted exponents are below $999.863$ at rank ten and below
$1000.061$ at rank eleven. Run the combined computation from the directory containing this file.

~~~sh
python3 -B cofactor_three_m26.py
~~~
