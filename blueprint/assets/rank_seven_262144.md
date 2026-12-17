# Rank-seven groups of order 262144

Let $P$ be a rank-seven group of order $2^{18}$. A central subgroup of
order two in its Frattini subgroup gives a rank-seven quotient $Q$ of
order $2^{17}$. As in the order-131072 central quotient proof, the
number of extensions per $Q$ is at most $|H^2(Q,C_2)|$.

## Quotients with an elementary center of order 64

Write $E=\Phi(Q)$, which has order $2^{10}$. The quotient count separates
[abelian $E$](abelian_262144.md), nonabelian $E$ with center of order
[128](rank7_center128.md) or [256](rank7_center256.md), and the
[smaller centers](rank7_small_centers.md). In the last branch, a bound for
one center type is multiplied by the number of nonabelian groups of
order 1024. The elementary center of order 64 gives the largest of
these bounds. There is a smaller number of groups $E$ with this center.

Fix $Z=C_2^6$ and an isomorphism class of $A=E/Z$, of order 16.
A polycyclic presentation of $A$ has four generators, four power
relations and six conjugation relations. Recording the central
values of these ten relators specifies the extension with fixed
generator lifts. In particular $\dim_{\mathbb F_2} H^2(A,C_2)\le10$.
Also $H^2(A,Z)=H^2(A,C_2)\otimes Z$. Under $\mathrm{GL}(6,2)$
on $Z$, a linear map to $Z$ is classified by its kernel.
Thus for each of the 14 groups $A$ there are at most
$\sum_{r=0}^{6}{10\brack r}_2$ orbits of extensions. Changes of basis
on $A$ can only reduce the number of isomorphism types of $E$.
The computation therefore replaces the multiplicity in this center
case by $14\sum_{r=0}^6{10\brack r}_2=3125256610$.
For the other small center types it uses the original multiplicity
bound with the maximum among those types.

## Extension exponents

Let $k=\log_2|Q'|$, let $c$ be the nilpotency class of $Q$, and let $v$
be the Frattini rank of $Q'/\gamma_3(Q)$. The tensor estimate over the
profiles of the central quotient gives a maximum exponent of 70
outside $k=10$ and either $c\le3$ or $(c,v)=(4,2)$.
The maximum inside those exceptional profiles is 72.

If $k=10$, then $Q'=\Phi(Q)$ and $Q/Q'$ is elementary abelian.
For $c\le3$, the subgroup $Q'$ is abelian because
$[\gamma_2(Q),\gamma_2(Q)]\subseteq\gamma_4(Q)=1$.
For $(c,v)=(4,2)$, the commutator map on the elementary abelian
abelianization makes $Q'/\gamma_3(Q)$ elementary abelian of
dimension two. Also $[\gamma_2(Q),\gamma_3(Q)]\subseteq\gamma_5(Q)=1$.
Thus $Z(E)$ contains $\gamma_3(Q)$ of order $2^8$.
In this case $E$ is abelian or has center of order 256.

The computation multiplies the general improved quotient count by $2^{70}$.
It adds $2^{72}$ times the count for abelian Frattini subgroups and
nonabelian Frattini subgroups with center of order 256.
The resulting normal-Sylow count with action weight 209 is below
$2^{420}$. It covers only rank seven in the order-786432 comparison.

Run the exact integer check from the directory containing this file.

These commands use [`rank_seven_262144.py`](rank_seven_262144.py).

~~~sh
python3 -B rank_seven_262144.py
~~~
