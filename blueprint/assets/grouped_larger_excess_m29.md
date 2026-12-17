# Grouping central lifts for larger abelianization excess

Let $P$ be a finite 2-group with order $2^n$, generator rank $d$,
derived order $2^k$, class $c$, and first commutator rank $f$.
Write $s=n-d-k$ for the excess of the abelianization order
exponent over its rank. The grouped central quotient count also
works for $s\ge2$, when a lower central factor can have exponent
greater than two. The [integer recurrence](grouped_larger_excess_m29.py)
counts its possible abelian kernels by type.

Repeatedly remove a central involution from the last nonzero lower
central term. Each step preserves $s$ and $d$ until the group is
abelian. Combine consecutive steps whose groups before removal have
the same class. Every involution in a block comes from the image of
the last lower central term of its starting group. The full kernel
of a block is therefore contained in that term. It is central and
contained in the derived subgroup.

The logarithms of the cyclic orders of $P/P'$ sum to $d+s$. For
two different cyclic generators, the smaller of their logarithms
is at most $1+\lfloor s/2\rfloor$. The brackets of the cyclic
generators generate the first commutator layer, and each has order
at most the smaller of those cyclic orders. By generation of the
graded Lie ring in degree one, every later layer has exponent
bounded by the exponent of the first commutator layer. Thus the
kernel of each block has exponent at most $2^{1+\lfloor s/2\rfloor}$.

Fix the quotient $Q$ at the lower end of a block and let
$\dim H^2(Q,\mathbb F_2)\le E$. For an elementary kernel $K$ of order
$2^w$, the injective transgression gives a $w$-space in
$H^2(Q,\mathbb F_2)$, with at most ${E\brack w}_2$ possibilities. For
another abelian type $K$ of the same order, its filtration by cyclic
factors of order two gives $|H^2(Q,K)|\le2^{wE}$ by the long exact
sequence. Every admissible extension again has injective
transgression from $\operatorname{Hom}(K,\mathbb F_2)$ because
$K\subseteq P'$. An automorphism of $K$ fixing the extension class
fixes this homomorphism space pointwise, so it acts trivially on
$K/2K$. Therefore the orbit of each admissible class under
$\operatorname{Aut}(K)$ has size at least that of the reduction of
$\operatorname{Aut}(K)$ on $K/2K$.

With $m_a$ cyclic factors of exponent $2^a$ in $K$, the reduction
preserves the flag on $K/2K$ from the images of the subgroups of
elements killed by $2^a$. It is the full group preserving this
flag. Each compatible block matrix lifts to an endomorphism by
choosing homomorphisms between the cyclic groups, and invertibility
modulo two makes the lift an automorphism. Its order is
$$
2^{\sum_{a<b}m_am_b}\prod_a|\operatorname{GL}(m_a,2)|.
$$
Divide $2^{wE}$ by this order and round down. The sum of these
integer bounds over kernel types is an upper bound on the
extensions for the entire block of width $w$.

Sum over the possible widths. For a fixed width use the maximum
continuation bound among the allowed quotient profiles, since the
kernel-type count already bounds their total immediate extensions.
The first block can preserve class if the chain was stopped partway
through a layer. Every subsequent block raises class by one. The
first commutator rank is fixed for blocks ending in class at least
three, and can increase by at most $w$ for class-two blocks. These
profile restrictions determine the transitions in the recurrence.

For the exponent-29 comparison, the order-$2^{d+10}$ seeds of
profile $(k,c,f)=(8,4,2)$ now have weighted continuation counts
below $2^{1411.070}$ at $d=12$ and $2^{1419.911}$ at $d=13$.
These use the established direct seed counts and the exact grouped
lift recurrence to exponent $27$.
