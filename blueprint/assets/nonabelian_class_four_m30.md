# Nonabelian Frattini term for first commutator rank five

Let $P$ have elementary abelianization of rank $d$ and class four.
Let $E=P'=\Phi(P)$ have order $2^{10}$, assume $E$ is nonabelian,
and suppose $E/\gamma_3(P)$ has rank five. The
[earlier nonabelian count](nonabelian_class_four_m28.md) applies
with $5\le\log_2|Z(E)|\le8$. Indeed $\gamma_3(P)$ has order $2^5$ and
lies in $Z(E)$. Its commutator with $P$ is $\gamma_4(P)\ne1$, so the
action on the center is nontrivial. As before, $P$ acts trivially on
$E/Z(E)$. Count centers of order $2^5$ by the same formula as the
other center orders.

When $Z=Z(E)$ is elementary of order $2^8$, the quotient $E/Z$ is
$C_2^2$. Fix two lifts $a,b\in E$ of a basis. Write $W\le Z$ for the
span of $a^2,b^2,[a,b]$, of dimension $h\le3$. Every automorphism of
$E$ inducing the identity on $E/Z$ fixes these three vectors. Indeed
it changes each lift by a central element of order at most two, so
each square and the commutator are preserved. Conversely the full
pointwise stabilizer of $W$ in $\operatorname{GL}(Z)$ extends to
automorphisms of $E$ fixing $a,b$, since these squares and commutator,
together with the relations in $Z$, give the multiplication in
the normal forms with exponents zero or one on $a,b$.

Count the projected action images whose nonidentity differences from
the identity all have rank one. Products of any two of these
differences vanish. For equal image lines this follows from their
squares being zero. For distinct lines it follows from commutation
since the product has image contained in both lines. Therefore the
differences form a linear space. They share an image line or a common
functional because two rank-one maps with distinct image lines and
distinct functionals have sum of rank two.

In the common-image case, the line has at most $2^h$ orbits under
the pointwise stabilizer of $W$. These are the $2^h-1$ lines in $W$
and at most one orbit of lines outside. For a fixed line $L$, the
functional space lies in $(W+L)^\perp$ since the action fixes $W$
and each difference has square zero. The pointwise stabilizer of
$W+L$ acts transitively on the spaces of each dimension in this
annihilator. Thus the bound $2^h$ applies to action images of each
rank $s$ in the common-image case.

In the common-functional case, all nonzero functionals vanishing on
$W$ are conjugate under its pointwise stabilizer. Fix one such
functional $\lambda$. The image space lies in $\ker\lambda$. The
pointwise stabilizer of $W$ in $\operatorname{GL}(\ker\lambda)$
extends to the pointwise stabilizer of $W$ and $\lambda$ in
$\operatorname{GL}(Z)$. It acts transitively on spaces of dimension
$s$ with a prescribed intersection with $W$, by extending a basis.
Thus the number of possibilities is at most
$\sum_{t\le\min(s,h)}{h\brack t}_2$ in this case. Counting each
projected action up to these extendible conjugacies leaves the
same outer lift bound for each representative. Take the minimum
of this normalization and the previous count of projected actions.

The [exact computation](nonabelian_class_four_m30.py) applies this change
only in the rank-one bucket for the elementary center of order
$2^8$. At $d=13$ the resulting nonabelian term has base-two
logarithm $746.609810$ and is less than $2^{747}$.
