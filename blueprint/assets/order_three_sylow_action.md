# Counting order-three actions through the Frattini quotient

For a finite 2-group $P$ of Frattini rank $d$, the number of actions of
$C_3$ on $P$ up to conjugacy in $\operatorname{Aut}(P)$ is at most
$(15/4)^{\lfloor d/2\rfloor}$. In particular, the number of groups of
order $3|P|$ having $P$ as their Sylow 2-subgroup and having a normal
Sylow subgroup is at most
$$
2^d+(15/4)^{\lfloor d/2\rfloor}
\le 2^d\bigl(1+(15/16)^{\lfloor d/2\rfloor}\bigr).
$$

Fix a Sylow 3-subgroup of $\operatorname{Aut}(P)$. Every action has a
representative whose generator image lies in this subgroup. Its
projection into $\operatorname{GL}(d,2)$ is injective, since the
Frattini kernel is a 2-group. By Sylow conjugacy the projected
subgroup can be placed inside any chosen Sylow 3-subgroup of the
linear group. It suffices to bound the elements of order dividing
three in that linear Sylow subgroup.

Put $b=\lfloor d/2\rfloor$. Decompose a vector space of dimension $d$
into $b$ planes and one residual line if $d$ is odd. A linear
subgroup $C_3^b\rtimes R_b$ acts by a fixed cyclic group of order
three on each plane and by a Sylow 3-subgroup $R_b$ of the
permutation group on the planes. Its order is the full 3-part of
$|\operatorname{GL}(d,2)|$. Indeed, $v_3(2^{2i}-1)=1+v_3(i)$ by
lifting the exponent, and $2^{2i-1}-1$ is prime to three.

For each $\sigma\in R_b$ with $\sigma^3=1$, write $t(\sigma)$ for its
number of 3-cycles. Among the $3^b$ lifts of $\sigma$ to the semidirect
product, exactly $3^{b-t(\sigma)}$ have cube one. On each 3-cycle the
three independent cyclic coordinates must have sum zero, and the
fixed points impose no conditions. Write
$$
S_b=\sum_{\substack{\sigma\in R_b\\\sigma^3=1}}3^{-t(\sigma)}.
$$
The required count in the linear Sylow subgroup is $3^bS_b$.

For $b=3^k$, use the usual iterated wreath product Sylow subgroup,
with $R_b=R_{b/3}^3\rtimes C_3$ for $k\ge1$. Elements that act
trivially on the three blocks contribute $S_{b/3}^3$. Each nontrivial
cyclic permutation of the blocks gives $|R_{b/3}|^2$ choices that cube
to one because two of the three within-block permutations determine
the third. Such an element has $b/3$ 3-cycles. Since
$|R_{b/3}|=3^{(b/3-1)/2}$, this yields
$$
S_1=1,\qquad S_b=S_{b/3}^3+2/3.
$$
Inductively $S_b\le(5/4)^b-1/4$ for powers of three. For the induction
put $x=(5/4)^{b/3}\ge5/4$ and use
$(x-1/4)^3+2/3\le x^3-1/4$, since
$3x^2/4-3x/16+1/64\ge61/64>11/12$. At arbitrary $b$, take products
of these Sylow subgroups on blocks given by the base-three digits of
$b$. This is a Sylow subgroup by the formula for $v_3(b!)$. The sum
$S_b$ factors across the blocks and is at most $(5/4)^b$, also at
$b=0$. Therefore $3^bS_b\le(15/4)^b$.

The groups with normal Sylow 2-subgroup are the corresponding
semidirect products. If the Sylow 3-subgroup is normal there are at
most $2^d$ homomorphisms from $P$ to $\operatorname{Aut}(C_3)=C_2$.
Both statements use Schur–Zassenhaus, which applies to these coprime
extensions.
