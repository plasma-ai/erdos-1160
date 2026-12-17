# Nonabelian Frattini groups in the class-four seed

Let $P$ have elementary abelianization of rank $d$, class four,
and derived subgroup $E=P'=\Phi(P)$ of order $2^{10}$. Let $f$
be the rank of $E/\gamma_3(P)$. Assume $E$ is nonabelian and
write $Z=Z(E)$.

The lower central relation $[\gamma_2(P),\gamma_3(P)]\subseteq
\gamma_5(P)=1$ gives $\gamma_3(P)\subseteq Z$. The quotient
$Q=E/Z$ is elementary abelian, as it is a quotient of the
elementary abelian first commutator layer. Write $2^\ell=|Z|$,
$e=d(Z)$, and $q=10-\ell$. Then $10-f\le\ell\le8$. The upper
bound holds because a cyclic central quotient forces $E$ to be
abelian.

The action of $P$ on $Q$ is trivial since $[P,E]\subseteq Z$.
Its action on $Z$ is nontrivial, since otherwise $P$ would
centralize $\gamma_3(P)$, forcing $\gamma_4(P)=1$. An
automorphism of $E$ fixing $Z$ pointwise and inducing the identity
on $Q$ is determined by its central change on each coset. These
changes lie in $\operatorname{Hom}(Q,Z)$, an elementary abelian
group of order $2^{qe}$. The inner automorphisms of $E$ form a
subgroup of order $2^q$ that acts trivially on both $Q$ and $Z$.
Therefore, inside the outer automorphisms acting trivially on $Q$,
the kernel of restriction to $Z$ is elementary abelian of order
at most $2^{q(e-1)}$.

For a fixed elementary action image of rank $s$ on $Z$, count each
possible lift of that image to the outer automorphism group by
choosing its kernel and lifts of a basis. For a kernel of rank $r$
the upper bound is
${u\brack r}_2 2^{(u-r)s}$, with $u=q(e-1)$ and $r\le d-s$.
Summing over $r$ gives the multiplier in the computation. An outer
action homomorphism from the elementary quotient $P/E$ is
determined up to a change of basis by its image, so this also
bounds the possible actions for that projected image. Fix a Sylow
2-subgroup of the outer automorphisms inducing the identity on $Q$.
Conjugacy puts each elementary outer action image into that subgroup.
Its projection lies in a Sylow 2-subgroup of $\operatorname{Aut}(Z)$,
so the counts for the latter provide upper bounds.

Classify the projected images by the largest logarithm $a$ of the
order of $\operatorname{im}(1-\tau)$ among their elements. They have
$a\ge1$. If $a=1$ use the established rank-one image count. If
$a=2$ use the count of Sylow involutions of difference order at
most four, and if $a\ge3$ use all Sylow involutions. The tables at
order $2^8$ also bound smaller center types by adjoining an elementary
abelian factor on which all automorphisms act trivially. The embedding
preserves the deviation order. The Sylow order of the original type
is a second cap.

For a chosen action element $\tau$ in one of these buckets, let
$b$ be the logarithm of the order of $\operatorname{im}(1+\tau)$.
Since $(1-\tau)Z\subseteq(1+\tau)Z+2Z$ we have
$b\ge\max(0,a-(\ell-e))$. The cyclic cohomology argument gives
at most
$$
2^{\binom d2(\ell-a)+d\min(e,\ell-a-b)}
$$
extensions for the outer action. This bound decreases as the
lower bound on $a$ increases. For the last bucket it thus suffices
to insert $a=3$. The center type and the elementary quotient
$Q$ also bound the possible groups $E$ by the established
square and commutator parameter count. The same argument applies
at every $q$, with $\binom{q+1}{2}$ parameters.

The [integer computation](nonabelian_class_four_m28.py) combines these
factors. At $f=4$ it gives nonabelian-term exponents below $586.369$,
$663.321$, and $750.188$ for $d=11,12,13$ respectively. The earlier
bound for the abelian terms can be added directly.
[Earlier center action and kernel counts](rank8_high_centers.md)
