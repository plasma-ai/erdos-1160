# Upper-half cumulative group count for m=14, 15, and 16

Let $g(n)$ be the number of isomorphism classes of groups of order $n$.
For $m=14,15,16$, we prove
$$
\sum_{2^{m-1}<n<2^m}g(n)<g(2^m).
$$
This is the interval version of the cumulative comparison discussed
on the problem forum. The left endpoint $2^{m-1}$ is excluded. [Erdős #1160 forum](https://www.erdosproblems.com/forum/thread/1160?embed=1)

For $m=14$ and $m=15$ sum the upper bounds already proved for those
intervals. For $m=16$ use the same bounds as in the all-orders
comparison, with one improvement at $57344=7\cdot2^{13}$ below.

| $m$ | Upper bound for the sum | Lower bound for $g(2^m)$ |
| ---: | ---: | ---: |
| 14 | 5379634592245664561511600896453962851 | 7707603719228216626953140937901667783 |
| 15 | 35212960144958087220654773054888235790725457977 | 134517458913861278257326475099702427560082662145 |
| 16 | 205539516595219010792440754181926411676926707351586761017604 | 296096176852578371364067646810271850528405709903493587039826 |

## Order 57344

A group $G$ of order $7\cdot2^{13}$ is solvable by Burnside's
two-prime theorem. If at least one Sylow subgroup is normal, it is
a semidirect product. For each Sylow 2-subgroup $P$ of rank $d$,
there are at most $2^d$ actions of $P$ on $C_7$, since the Sylow
2-subgroup of $\operatorname{Aut}(C_7)$ has order two. There are at
most $|\mathrm{GL}(d,2)|_7$ actions of $C_7$ on $P$ up to conjugacy,
using the 2-group kernel of the Frattini automorphism action.
Use the [order 24576](order_24576.md) bounds for the Sylow 2-subgroup
and the [rank-nine and rank-ten bounds](corank_four_bounds.md).

Otherwise act on the seven cosets of a Sylow 2-subgroup. The
solvable image is a faithful transitive group of prime degree. A
minimal normal subgroup is elementary abelian, and its orbits form
a block system. It is nontrivial and thus transitive. It is also
regular, since only the identity in a transitive abelian subgroup
can fix any point. It is therefore a cyclic subgroup of order
seven. Its centralizer in the permutations of the seven points is
itself, so the image embeds into $C_7\rtimes C_6$. Since the image
order divides $7\cdot2^{13}$ and the Sylow 2-subgroup is not
normal, the image is $D_{14}$. Put $P$ for the order-$2^{12}$ kernel
and $M$ for the preimage of $C_7$. By Schur–Zassenhaus, $M=P\rtimes
C_7$. The action of a fixed generator of $C_7$ is an automorphism
$\alpha$ of order seven. If this action were trivial, the Sylow
7-subgroup would be unique in $M$ and therefore normal in $G$.

The Frattini argument gives an element $t$ normalizing that
Sylow 7-subgroup and lifting a reflection. The action $\beta$ of
$t$ on $P$ inverts $\alpha$. In addition $\beta^2$ is inner.
The group is determined by $\alpha,\beta,t^2$ and the prescribed
inversion action of $t$ on $C_7$. These data give a presentation
as the extension of $M$ by an element whose square is $t^2$.
For each isomorphism class of $P$ we fix a representative.
We count maps from a fixed abstract $C_7$ up to conjugacy by
$\operatorname{Aut}(P)$, without identifying different generators
of the source. Any such map has its image conjugate into a fixed
Sylow 7-subgroup of $\operatorname{Aut}(P)$. When moving to a
chosen representative for $\alpha$, conjugate $\beta$ and
transport $t^2$ by the same kernel isomorphism. Thus the action
factor $|\mathrm{GL}(d,2)|_7$ covers every set of extension data.

The Frattini quotient $V=P/\Phi(P)$ has dimension $d$. Over
$\mathbb F_2$ the cyclic group of order seven has two nontrivial
simple modules, each of dimension three. They are interchanged by
inversion, as the two orbits of exponent multiplication by two
in $(\mathbb Z/7\mathbb Z)^\times$ are interchanged by negation.
An inverting involution on $V$ requires the two simple multiplicities
to be equal, say $r\ge1$. Thus $f=d-6r$ is the fixed dimension.
On the two moving parts, choose one intertwining isomorphism,
with $|\mathrm{GL}(r,8)|$ choices, and the other is its inverse.
On the fixed part the number of square-one maps is
$$
\sum_{j=0}^{\lfloor f/2\rfloor}{f\brack j}_2{f-j\brack j}_2
|\mathrm{GL}(j,2)|.
$$
This counts rank-$j$ square-zero differences from the identity
by their images, kernels, and induced isomorphisms. Each possible
linear action lifts to at most $2^{d(12-d)}$ automorphisms of $P$
by choosing generator images, and there are at most $2^{12}$
choices for $t^2$. The existing tensor bound supplies the counts
of possible $P$. Summing over ranks and simple multiplicities yields
$$
g(57344)\le9626047900214833296578881375709007557120520910012<2^{163}.
$$

Run the [exact computation](upper_half_65536.py) with Python 3 in the
directory containing this file. It checks all three inequalities by integer
cross multiplication.
