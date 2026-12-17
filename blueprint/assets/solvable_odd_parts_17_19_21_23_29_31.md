# Solvable groups at six odd parts from seventeen through thirty-one

For every $26\le m\le64$, the total number of solvable mixed even
groups of order below $2^m$ with odd part in
$\{17,19,21,23,29,31\}$ is less than $g(2^m)/1024$.
The [program](solvable_odd_parts_17_19_21_23_29_31.py) uses the
marked Sylow and fixed-kernel estimates from the
[larger odd-part proof](solvable_odd_parts_at_least_33.md).
It also uses the higher of the rational Higman exponent
and the exact integer lower exponent from the Higman ratios.
The minimum gap after reserving $g(2^m)/16$ is $97/16$ bits.

For a solvable group of odd part 21, let $\Gamma=G/O_2(G)$.
Its Fitting subgroup is $C_{21}$ or $C_7$ since the only
other nontrivial possibility is $C_3$, whose automorphism
group cannot contain a factor of seven. Both Fitting
subgroups are cyclic, so their quotient in $\Gamma$ is
abelian via the automorphism embedding. The full odd Hall
subgroup $H$ of $\Gamma$ is normal by taking the preimage
of the odd Sylow group in that abelian quotient.
The Sylow $2$-subgroup $T$ embeds into $C_2^2$ and has
at most three presentation relators and coinvariant
correction at most one.

Use the normalizer estimate for $H$ from the larger
odd-part proof when its action on $O_2(G)$ is nontrivial.
When that action is trivial, its lift is a normal odd
Hall subgroup of $G$ by uniqueness of the complement.
There are two groups of order 21, cyclic and the
nontrivial semidirect product of $C_7$ by $C_3$.
In either case its automorphism group has $2$-part at
most four, by choosing invariant odd Sylow subgroups
and restricting. Thus the split extension counts have
weight at most $2^{2d+1}$ over a Sylow $2$-subgroup of
rank $d$. All the remaining five odd parts are prime and
use the fixed quotient and rank comparisons directly.
