# Nonsolvable group counts through order 2097151

The [integer computation](nonsolvable_2097152.py) bounds the sum of nonsolvable group
counts over $2^{20}<n<2^{21}$ by $2^{474}$. The Higman construction at order
$2^{21}$ with quotient dimension 13 and Frattini dimension 8 gives more than
$2^{498}$ groups.

The computation uses the normal-kernel recurrence from the smaller-order
nonsolvable counts. If the solvable radical $R$ is nontrivial, it contains an
elementary abelian minimal normal subgroup $N$ of the whole group. The
quotient by $N$ is nonsolvable and its order is below $2^{20}$. The prior
bound for that quotient and the existing elementary abelian extension bound
apply. When $R=1$, the socle $S$ is a product of nonabelian simple factors,
and $G$ embeds in $\operatorname{Aut}(S)$ via conjugation. The overgroups of
$S$ in $\operatorname{Aut}(S)$ correspond to subgroups of
$\operatorname{Out}(S)$. A subgroup of order $i$ has a generating tuple of
length at most $\Omega(i)$, which counts prime factors with multiplicity.
The computation uses the bound $|\operatorname{Out}(S)|^{\Omega(i)}$.

The ten additional simple types above $2^{20}$ have the following orders and
outer automorphism group orders. All previous 57 types are retained.
[Breuer's simple groups by order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

| Simple order | Outer order |
| ---: | ---: |
| 1123980 | 2 |
| 1285608 | 2 |
| 1342740 | 2 |
| 1451520 | 1 |
| 1653900 | 2 |
| 1721400 | 2 |
| 1814400 | 2 |
| 1876896 | 6 |
| 1934868 | 2 |
| 2097024 | 7 |

The computation forms products of up to three factors, with repeats allowed. Four
factors have order at least $60^4$. For each product it multiplies the outer
orders of the factors by the factorial of each isomorphism type's
multiplicity. The three-factor products are $A_5^3$,
$A_5^2\times L_2(7)$, $A_5^2\times A_6$, $A_5\times L_2(7)^2$ and
$A_5^2\times L_2(8)$, with outer orders 48, 16, 32, 16 and 24 respectively.
The last socle has the same order as $A_{10}$.

The recurrence covers all but six orders in the comparison. At these
orders the computation checks that no product of two simple orders divides the
order and verifies the possible sizes of $G/R$ using the simple and outer
orders. It then uses the presentations below. The separate [mixed-radical
estimates](mixed_radical_m21.md) cover the three orders without a marking in
this table.

| Order | Possible orders of $G/R$ | Marking used for each quotient | Upper bound |
| ---: | --- | --- | ---: |
| 1228800 | 60, 120 | See mixed-radical estimates | $2^{474}$ |
| 1376256 | 168, 336 | Orders 7, 3 | $2^{324}$ |
| 1474560 | 60, 120, 360, 720, 1440 | See mixed-radical estimates | $2^{460}$ |
| 1720320 | 60, 120, 168, 336 | Orders 5, 5, 7, 3 | $2^{352}$ |
| 1966080 | 60, 120 | Orders 3, 5 | $2^{423}$ |
| 2064384 | 168, 336, 504 | See mixed-radical estimates | $2^{448}$ |

For the three orders handled in the computation, the quotients are among $A_5$,
$S_5$, $L_2(7)$, and $\operatorname{PGL}_2(7)$, each determined by its order.
Use their two-generator presentations with 3, 5, 4, and 4 relators,
respectively. The indicated marked generator of prime order $\ell$ has an
explicit order relator. Replace a generator by the product of the generators
when the needed marking is the order of that product. [ATLAS presentations for $A_5$ and $S_5$](https://brauer.maths.qmul.ac.uk/Atlas/alt/A5/A5.html#pres) · [ATLAS presentations for $L_2(7)$ and $\operatorname{PGL}_2(7)$](https://brauer.maths.qmul.ac.uk/Atlas/lin/L27/L27.html#pres)

In each case $\ell$ is coprime to $|R|$. The marked generator lifts to one
of order $\ell$ by Schur-Zassenhaus in its cyclic preimage. Relabel $R$ so
this lift acts as an element of a fixed Sylow $\ell$-subgroup of
$\operatorname{Aut}(R)$. The marked order relator has kernel value 1. An
automorphism for the second lift and $r$ values in $R$ for the remaining
relators suffice to determine the extension up to isomorphism. Indeed, the
kernel presentation, the specified conjugation actions and the quotient
relators with their specified values present a group of order at most
$|R||G/R|$ which maps onto the extension. There are at most $|R|^d$ choices
for the second lift's automorphism if $R$ has a generating tuple of length
$d$.

For a radical of order $2^a$ and Frattini rank $d$, a Sylow $\ell$-subgroup
of $\operatorname{Aut}(R)$ injects into $\operatorname{GL}(d,2)$, since the
kernel of the Frattini action is a 2-group. Hence the bound for each radical is
$|\operatorname{GL}(d,2)|_\ell |R|^{d+r}$. Use the existing rank bounds for
the number of radical types and sum over $d$.

For a radical of order $2^a q$ with odd prime $q$, a Sylow $\ell$-subgroup of
$\operatorname{Aut}(R)$ fixes some Sylow 2-subgroup and some Sylow
$q$-subgroup of $R$. Each of the two numbers of Sylow subgroups divides
$|R|$, so the action of the $\ell$-group on each set has a fixed point.
The two fixed subgroups generate $R$, and restriction injects into the
product of their automorphism groups. The bound for each radical is thus
$|\operatorname{GL}(a,2)|_\ell (q-1)_\ell |R|^{a+1+r}$. Use the earlier
whole-order bounds for the number of possibilities for $R$.

Run the computation from the directory containing this file.

```sh
python3 -B nonsolvable_2097152.py
```
