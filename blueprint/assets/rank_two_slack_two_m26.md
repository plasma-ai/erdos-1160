# Rank-twelve class-three seeds with abelianization excess two

Consider a group $P$ of order $2^{22}$, rank twelve, class three,
and derived order $2^8$. Suppose $L_2=P'/\gamma_3(P)$ has rank two.
Then the number of isomorphism types is below $2^{650}$.

Write $A=P/P'$ and $L_3=\gamma_3(P)$. The group $A$ has order
$2^{14}$ and rank twelve, so it is $C_8\times C_2^{11}$ or
$C_4^2\times C_2^{10}$. The bracket gives a surjection
$\bigwedge^2 A\to L_2$. These exterior squares are elementary abelian
except for the single $C_4$ factor from the two order-four generators
of the second type. Thus $L_2$ is $C_2^2$ or $C_4\times C_2$.

Put $Q=P/\gamma_3(P)$ and let $2^w=|L_2|$. Given $A,L_2$, the
classes in $H^2(A,L_2)$ count the central extensions forming $Q$.
The existing central lift bounds for $Q$ give
$\dim H^2(Q,\mathbb F_2)\le82$ at $(n,d,k,c,f)=(16,12,2,2,2)$
and $\dim H^2(Q,\mathbb F_2)\le83$ at $(17,12,3,2,2)$.
For a fixed $L_3$ of order $2^{8-w}$, a coefficient filtration with
factors of order two bounds the number of classes in $H^2(Q,L_3)$ by
$2^{(8-w)\dim H^2(Q,\mathbb F_2)}$. The long exact cohomology sequence
gives this estimate since $Q$ acts trivially on the central subgroup
$L_3$ and on each factor of the filtration.

If $w=2$, then $L_3=C_2^6$, since the bilinear commutators $[L_2,A]$
generate $L_3$. Here $\dim H^2(A,\mathbb F_2)=78$ for either $A$
and the upper bound is $2\cdot2^{156+6\cdot82}=2^{649}$.

If $w=3$, then $A=C_4^2\times C_2^{10}$. The universal coefficient
sequence computes $\log_2|H^2(A,C_4\times C_2)|=159$. The coefficient
$C_4$ gives $14$ bits from $\operatorname{Ext}^1(A,C_4)$ and $67$
from $\operatorname{Hom}(\bigwedge^2 A,C_4)$. The coefficient $C_2$
gives $78$ bits. There are at most $2^5$ abelian types for $L_3$ of
order $2^5$, by bounding partitions by ordered compositions. This
branch contributes at most $2^{159+5(1+83)}=2^{579}$.

The two bounds sum to less than $2^{650}$. The
[program](rank_two_slack_two_m26.py) evaluates the central lift bounds
and checks this inequality with integers.

~~~sh
python3 -B rank_two_slack_two_m26.py
~~~
