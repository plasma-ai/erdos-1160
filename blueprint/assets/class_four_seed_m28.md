# Rank-thirteen class-four seed with first commutator rank four

Let $P$ have order $2^{23}$, elementary abelianization of rank thirteen,
class four, and first commutator rank four. The bound in
[`class_four_seed_m28.py`](class_four_seed_m28.py) for this seed has
base-two logarithm below $768.881072$. With the established grouped central
lifts to order $2^{26}$ and the normal Sylow weight, the branch has
logarithm below $1272.759641$, less than $2^{-16}$ times the Higman lower bound
for $g(2^{28})$ with parameters $(18,10)$.

Start from the [exponent-27 seed count](normal_rank_actions_m27.md)
and keep its extension counting rules. Two restrictions remove terms
from that bound.

## Nonabelian Frattini subgroup

Write $E=P'=\Phi(P)$ and $B=\gamma_3(P)$. Since
$[\gamma_2(P),\gamma_3(P)]\le\gamma_5(P)=1$, we have $B\le Z(E)$.
The subgroup $\gamma_4(P)=[B,P]$ is nontrivial, so the image of $P/E$
in the action on $Z(E)$ is nontrivial. For the nonabelian types of $E$
with center of order $256$, remove the term for the trivial action on
that center from `rank8_high_centers.bound_center_256()`.

For a center type of rank $a$, this term is the count of types of
$E$ with that center and quotient $C_2^2$, times the bound for lifts
of the trivial center action, times $2^{a\binom{d+1}2}$. The bound for
the lifts of the action is $\sum_{s\le\min(d,2a-1)}{2a-1\brack s}_2$.
The integer computation subtracts precisely this term summed over center
types. An independent [nonabelian count](nonabelian_class_four_m28.md)
also conditions on the rank of the central quotient and the trivial
action on that quotient. The computation takes the smaller upper bound for
the entire nonabelian term at first rank four.

## Frattini subgroup of type $C_4\times C_2^8$

Suppose all action differences have rank at most two in the binary
coordinates of the exponent-27 argument. That argument normalizes
two differences $M,N$ with $MNv\ne0$ for some $v$. The standard
four-dimensional summand has basis $v,x=Mv,y=Nv,z=MNv$. Off this
summand there is a six-dimensional common trivial summand $W$.
Let $H=E[2]$ and $L=2E$, respectively a hyperplane and a line in
the binary coordinate space. The image of each difference lies in
$H$, and each kills $L$. Therefore

$$
\langle x,y,z\rangle\le H,\qquad L\le H\cap(\langle z\rangle\oplus W).
$$

There are $2^7-1$ hyperplanes containing $\langle x,y,z\rangle$.
Exactly one also contains $\langle z\rangle\oplus W$, in which case
there are $2^7-1$ choices for $L$. In the other $2^7-2$ hyperplanes,
the intersection has dimension six, giving $2^6-1$ choices. Thus
there are at most $8065$ compatibility flags for the normalized pair.
Use this in place of the count of all flags.

The doubling map $D=2$ has image $L$ and vanishes on $H$. The norm
for the involution $1+M$ is $D+M$. When $L$ is outside $\operatorname{im}M$,
reduction modulo $L$ retains rank two. If $L$ is inside
$\operatorname{im}M$, it lies in its intersection with the common
kernel of $M,N$, so $L=\langle z\rangle$. In that case $(D+M)y=z$
since $y\in H$. Also $(D+M)v\equiv x\bmod L$, independent of $z$.
Thus the norm has rank at least two in either case. The extension
count for this action has exponent at most $8\binom d2+6d$, from
the cyclic splitting bound with fixed group order $2^8$ and positive
cyclic cohomology of order at most $2^6$. This saves $d$ bits over
the previous allowance for maximal rank two. The terms for greater
maximal rank remain valid unchanged.
