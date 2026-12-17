# Comparing group counts by central Frattini extensions

Write $g_d(2^n)$ for the number of 2-groups of order $2^n$ and
Frattini rank $d$. Let $P$ be a 2-group of order $2^a$ and rank $d$,
with $P_2=\Phi(P)$ and $P_3=P_2^2[P_2,P]$. Put $V=P/P_2$,
$w=\log_2|P_2|$, $w_0=\dim(P_2/P_3)$, and let $A$ be the image
of $\operatorname{Aut}(P)$ in $\operatorname{GL}(V)$.

For $b\ge1$ put $D=d(d+1)/2$ and $z(P)=\dim (Z(P)\cap P_2)[2]$.
Here $[2]$ denotes the subgroup of elements whose square is the identity.
Assume $D-w_0\ge z(P)+b$. The five-term sequence shows that the image of inflation from
$H^2(V,\mathbb F_2)$ to $H^2(P,\mathbb F_2)$ has dimension $D-w_0$.
Indeed, inflation of degree one is an isomorphism and the invariant
homomorphisms from $P_2$ to $\mathbb F_2$ are dual to $P_2/P_3$.

Each $b$-dimensional subspace in that image gives a central extension
of $P$ by $B=C_2^b$ by taking a basis of the subspace as coordinates.
The transgression from $H^1(B,\mathbb F_2)$ is injective. Thus $B$ lies
inside the Frattini subgroup of the extension $E$ and $E$ has rank $d$.
Changing basis of $B$ preserves the subspace. An isomorphism of pairs
$(E,B)$ induces an automorphism on $P$ whose action on the inflation
image is determined by its image in $A$. There are therefore at least
${D-w_0\brack b}_2/|A|$ isomorphism types of pairs above $P$.

The elementary abelian subgroup
$(Z(E)\cap\Phi(E))[2]$ maps into $(Z(P)\cap P_2)[2]$ with kernel $B$,
so the number of possible marks in $E$ is at most ${z(P)+b\brack b}_2$.
Give each pair this reciprocal weight. For a fixed group $E$ every
weight is at most the reciprocal of its total number of possible
marks, so all pairs contribute no more than one, including pairs
from different source types, since the marked kernel determines its quotient. By the product
formula for the Gaussian quotient,
$$
\frac{{D-w_0\brack b}_2}{{z(P)+b\brack b}_2}
\ge 2^{b(D-w_0-z(P)-b)}.
$$
The other factors in the quotient are at least one, because each
numerator term has the form $1-2^{i-D+w_0}$ and the corresponding
denominator is $1-2^{i-z(P)-b}$.

Thus for fixed $(a,d,b)$, if $g_d(2^u)$ counts groups of order $2^u$
and rank $d$, then
$$
\sum_{[P]} |A(P)|^{-1}2^{b(D-w_0(P)-z(P)-b)}
\le g_d(2^{a+b}).
$$
For $a+b\le m$, multiplication by $C_2^{m-a-b}$ injects the targets
of this fixed order into the groups of order $2^m$ and rank $m-w-b$.
This uses [direct factor cancellation](order_4096.md).
In particular the different values of $w$ give disjoint target ranks.
