# Rank-nine Sylow kernels at order 524288

Let $P$ have order $2^{19}$ and Frattini rank nine, so $E=\Phi(P)$
has order $2^{10}$. The [rank-eight bounds at order $2^{18}$](rank_eight_262144.md)
use this same order of $E$. The three cases for its isomorphism type
are abelian, nonabelian with center of order 128 or 256, and
nonabelian with center of order at most 64.

For $V=C_2^d$, an outer action is specified up to changes of basis by
its elementary abelian image of rank at most $d$. Once its image on the
center is fixed with rank $s$, the bound on lifts is
$$
\sum_{r=0}^{\min(u,d-s)}{u\brack r}_2 2^{(u-r)s},
$$
where $2^u$ bounds the center-fixing kernel in the outer automorphism
Sylow subgroup. The bounds on $u$, the involution lists for the center
or the abelian kernel, and the multiplicities of isomorphism types all
depend on $E$ alone. They apply unchanged at $d=9$.

For a module $M$ of rank $e$, the cohomology bound on the extension
count is $2^{\binom{d+1}{2}e}$. To count a nontrivial center action,
split off a cyclic factor acting by an involution $\tau$. If $h$ bounds
the rank of the fixed module and $c$ bounds the logarithms of the
positive cyclic cohomology orders, the Lyndon, Hochschild and Serre
spectral sequence gives $2^{\binom d2 h+dc}$. The rank-eight proofs
bound $h$ and $c$ by properties of the involution on the module, so the
same choices apply at $d=9$ with the coefficients $36$ and $9$.
For the trivial and negation-generated actions the cohomology bound is
$2^{45e}$. Use $2^{45e}$ also for the exceptional sparse cases in the
rank-eight proofs where the maximal deviation comes only from negation.

The [integer computation](rank_nine_524288.py) gives the following bounds.

| Frattini subgroup | Upper bound |
| --- | ---: |
| Abelian | $2^{468}$ |
| Nonabelian with center of order 128 or 256 | $2^{454}$ |
| Nonabelian with center of order at most 64 | $2^{457}$ |

The exact sum times the [normal Sylow weight](order_98304.md)
$2^9+|\mathrm{GL}(9,2)|_3=755$ is below $2^{478}$. This is the
contribution of rank nine to the groups of order $3\cdot2^{19}$ with
at least one normal Sylow subgroup. It is below the Higman lower bound
on $g(2^{21})$.

Run from the directory containing this file with

```sh
python3 -B rank_nine_524288.py
```
