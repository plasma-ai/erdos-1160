# Class-four seed with abelianization excess two

Let $P$ have rank $d$, order $2^{d+10}$, class four, derived order
$2^8$, and first commutator rank two. Let $A=P/P'$ and write
$L_i=\gamma_i(P)/\gamma_{i+1}(P)$. The abelianization has order
$2^{d+2}$, so it has type $C_8\times C_2^{d-1}$ or
$C_4^2\times C_2^{d-2}$. Since $L_2$ is a quotient of $\bigwedge^2 A$,
the only possibilities for $L_2$ are $C_2^2$ and $C_4\times C_2$.

## Elementary first commutator layer

If $L_2$ is elementary, all $L_i$ for $i\ge2$ are elementary because
$[L_i,A]$ generates $L_{i+1}$ and the bracket is bilinear. Consider any
quotient $Q$ with the same abelianization and first layer, class at
least three, and derived order $2^k$. In the
[rank-two pencil estimate](s3_kernel_262144.md),
write $W=(Q/Z(Q))^{\mathrm{ab}}/2(Q/Z(Q))^{\mathrm{ab}}$.
Each tensor target there is canonically $L_i\otimes_{\mathbb F_2}W$,
since $L_i$ is elementary. Every commutator of weight at least two
on graded inputs factors through degree one modulo two, by multilinearity,
and vanishes when one of its inputs comes from the center. Thus the
maps $\Psi_i$ factor through $W^{\otimes(i+1)}$. The support and radical
arguments from the pencil estimate apply to these induced maps, as
they do for abelianization excess one. [Ellis and Wiegold’s inequality via Rai, Proposition 2.1](https://arxiv.org/html/2301.09101#S2)

The multiplier of $A$ is $\bigwedge^2 A$. For the first abelianization
type, each pair of distinct cyclic factors gives one factor of order
two. For the second type, the pair of order-four factors gives a
factor of order four and all other pairs give factors of order two.
Hence the abelianization multiplier adds at most one bit over the
elementary abelianization estimate. The universal coefficient term
still adds $d$ bits. The resulting bound is

$$\dim H^2(Q,\mathbb F_2)\le \binom{d+1}{2}+4k-4.$$

For each of the two abelianization types, the first extension by
$L_2=C_2^2$ is bounded by the Jacobi first-layer count from the
exponent-26 comparison. Indeed $L_3\ne0$, so Jacobi gives a nonzero
relation among the two commutator forms, which are forms on $A/2A$.
The lifts of these forms to $H^2(A,\mathbb F_2)$ have the same
$d$-dimensional space of power coordinates as before. For each
possible width of $L_3$, count extensions of $P/\gamma_3(P)$ by $L_3$
using a Gaussian coefficient. Do the same with $L_4$ and the
class-three quotient $P/\gamma_4(P)$, using the new bound above
for the second cohomology of this quotient. Each layer lies in the
derived subgroup, so the transgression is injective and classifies
these extensions up to a change of basis of the elementary kernel.

## First commutator layer of exponent four

Only $C_4^2\times C_2^{d-2}$ yields $L_2=C_4\times C_2$. The universal
coefficient sequence bounds the number of first extensions by
$2^{2\binom{d+1}{2}+3}$. For the coefficient $C_2$, each cyclic factor
of $A$ and each pair of factors contributes one bit. For the
coefficient $C_4$, the two order-four factors and the pair involving
both each contribute a second bit. All later $L_i$ have exponent at
most four by bilinearity. Count their abelian types by partitions of
the width. For a type of order $2^w$ extending a fixed quotient $Q$,
there are at most $2^{w\dim H^2(Q,\mathbb F_2)}$ central extension
classes. This follows by a filtration of the type with factors of
order two and the long exact sequence.

The [integer computation](class_four_excess_two_m29.py) uses these counts
for ranks twelve and thirteen, summing over the possible widths of
the third and fourth layers. After the central lifts to order $2^{27}$
and the normal Sylow weights, each contribution is less than
$2^{-18}$ times the Higman lower bound for $g(2^{29})$ with parameters
$(19,10)$.
