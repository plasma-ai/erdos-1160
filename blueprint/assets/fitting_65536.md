# Solvable group bounds above order 32768

The [integer computation](fitting_65536.py) bounds the number of solvable groups of each order $32769\le n<65536$ except $49152$. It takes the minimum of the [elementary normal subgroup bound](minimal_normal_65536.md) and the [odd Fitting subgroup bound](other_32768.md) applied with the kernel bounds below. An exact solvable count in the fixed Horn snapshot takes precedence in both methods. [Horn's count table](https://groups.quendi.de/)

## Changes to the odd Fitting calculation

For $n$ even, write $n=2^b h$ with $h$ odd. The odd Fitting calculation is the same as in the proof for order 32768. Use the sharper [rank-nine and rank-ten bounds](corank_four_bounds.md) for the possible Sylow $2$-groups of order 8192. For the other ranks above order 1024, use the [tensor-product bound](order_24576.md). For smaller $2$-group orders use the earlier rank bounds and the exact order-1024 rank counts. For $n$ odd the same Fitting argument applies with trivial coset kernel. Add the nilpotent groups of order $n$, whose count is the product of the counts of the Sylow groups. An odd group with its full order in the Fitting subgroup is nilpotent, and these are exactly the possible full-Fitting groups missed by the even-order formula when $b=0$.

The earlier mixed-order bounds, exact table entries, and prime-power bounds supply the quotient counts. If $p^e$ is a missing prime-power order, every group of that order is an extension of a group of order $p^{e-1}$ by central $C_p$. A polycyclic presentation of its quotient uses at most $e(e-1)/2$ relation words. Recording the lift of each relation gives at most $p^{e(e-1)/2}$ central extensions per quotient. This proves the recursive prime-power upper bound.

A second prime-power bound uses a fixed Frattini rank $d$. A group of
order $p^j$ and rank $d$ can be presented on $d$ generators with at most
$d(d+1)/2+d(j-d)$ relations, by the same lift-and-eliminate proof used
for order 8192. The proof works for any prime $p$. Start with the
elementary abelian quotient of order $p^d$, and at each step choose a
central kernel $C_p$ inside the Frattini subgroup. The lifts of the
$d$ generators generate the extension. At least one old relator
therefore has nontrivial kernel value, since otherwise the lifts
would give a section. Use that relator to eliminate the new kernel
generator and its defining relation, leaving at most $d$ additional
relations. The rank stays $d$ and the product of the extension bounds
is $p^{ed(e-d)/2}$ at order $p^e$. Sum over $1\le d\le e$ and take the
minimum with the previous bound. The order-$3^9$ count is already
included from Burrell in the proof at order 32768.

All calculations above use only the local count snapshot and previous proof formulas, including for orders past 50000 where no Horn row is available. The integer computation takes the solvable bound from either method and adds the exact or bounded nonsolvable count separately.
