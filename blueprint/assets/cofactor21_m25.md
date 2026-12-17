# The solvable groups of order $21\cdot 2^{20}$

The [exact calculation](cofactor21_m25.py) bounds the number of
solvable groups of order $21\cdot 2^{20}=22020096$ strictly
below $2^{717}$. It uses the same rank bounds up to order
$2^{20}$ that appear in the tracked finite comparisons.

Let $G$ be solvable of that order, put $P=O_2(G)$, and write
$Q=G/P$. The Fitting subgroup $A$ of $Q$ is nontrivial and odd,
since $O_2(Q)=1$. It is self-centralizing. Its order cannot be
three, since $\operatorname{Aut}(C_3)$ has no element of order
seven. Thus $A$ has order seven or twenty-one.

## Full odd part in the Fitting subgroup

If $A$ has order twenty-one, nilpotence gives $A=C_{21}$.
Schur–Zassenhaus makes $Q$ a semidirect product of $A$ by a
2-group. The complement acts faithfully on $A$ by the
self-centralizing property. Its image up to conjugation is a
subgroup of the Sylow 2-subgroup of $\operatorname{Aut}(C_{21})$.
This Sylow subgroup consists of the four multiplication maps by
$1,8,13,20$ modulo twenty-one. The existing cofactor-fifteen
extension calculation `cofactors_15_45.group_bound` applies with
these four automorphisms and the binary Frobenius on $C_{21}$.
Its normalizer method counts generator actions and relator values
in $C_P(A)$ using the dimensions of the fixed and moving linear
modules.

## Fitting subgroup of order seven

Here $Q/A$ embeds in $\operatorname{Aut}(C_7)=C_6$ and has odd
part three. It is therefore cyclic of order $s=3\cdot 2^j$ for
$j=0$ or one. Schur–Zassenhaus gives $Q=C_7\rtimes C_s$ with
faithful action. In the preimage of $A$, choose a complement
$\langle c\rangle$ to $P$, with $c$ of order seven. If the action
of $c$ on $P$ is trivial then this preimage is $P\times C_7$.
Its subgroup of order seven is characteristic and normal in
$G$. Such a group is a semidirect product of $C_7$ by a group
of order $3\cdot2^{20}$, with at most $6^{21}$ actions per
complement. The existing cofactor-three estimate applies to the
complement.

Otherwise normalize the action of $c$ into a fixed Sylow
7-subgroup of $\operatorname{Aut}(P)$, which has order at most
$|\operatorname{GL}(d,2)|_7$ for $d=d(P)$. Choose a lift $t$ of a
generator of $C_s$ that normalizes $\langle c\rangle$. Such a lift
exists by conjugacy of complements in the preimage of $A$.
Fix the generator of $C_s$ by specifying its action on $C_7$.
For instance, take multiplication by $2$ for $s=3$ or by $3$
for $s=6$.
The actions of $c,t$ and the value $t^s$ specify the group by
the extension presentation. If $j=0$, Schur–Zassenhaus lets us
take $t$ of order three inside the preimage of $C_3$ in
$N_G(\langle c\rangle)$. Its kernel over $C_3$ is $C_P(c)$.

The induced action of $c$ on the Frattini quotient has a fixed
part of dimension $f$ and two nontrivial types of dimension
three, with multiplicities $r_1,r_2$. These are the two
Frobenius orbits on nonzero characters of $C_7$. The induced
action of $t$ preserves each type when $j=0$, and interchanges
them when $j=1$, in which case $r_1=r_2$. In either case the
moving-part choices number at most
$|\operatorname{GL}(r_1,8)||\operatorname{GL}(r_2,8)|$. Once one
semilinear map between the indicated components is chosen,
all such maps differ by a linear automorphism over $\mathbb F_8$.
On the fixed part the action has order dividing $s$. Its
part of order dividing three has one conjugacy class per
multiplicity $b$ of the nontrivial degree-two type. This class
has size $|\operatorname{GL}(f,2)|/(|\operatorname{GL}(f-2b,2)|
|\operatorname{GL}(b,4)|)$. If $j=1$ it may be multiplied by an
involution, including the identity, in that centralizer. The
computation uses the existing exact involution count in each factor.

Let $w=\log_2|P|-d$. For a fixed induced action of $t$, two lifts
differ by an automorphism in the Frattini kernel that commutes
with $c$. At most $f+r_1+r_2$ generators are needed for the
Frattini quotient as a $C_7$-module. Their lifts and translates
under $c$ generate $P$, so the lift choices number at most
$2^{(f+r_1+r_2)w}$. For $j=1$, the element $t^s$ is fixed by
$c$, which permits at most $2^{f+w}$ choices. The computation takes
the maximum of the resulting extension count over the possible
profiles at each rank. Each actual action of $c$ on $P$ fixes
its profile, so overcounting its representatives does not
require summing the separate profile maxima.

## Computation

Run from the directory containing this file.

```shell
python3 -B cofactor21_m25.py
```

The full and proper Fitting bounds have base-two logarithms
approximately $708.442713$ and $716.974970$, respectively.
Their sum has base-two logarithm approximately $716.978862$.
The computation checks the strict bound with integer arithmetic.
