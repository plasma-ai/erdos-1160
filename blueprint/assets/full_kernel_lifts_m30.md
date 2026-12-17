# Counting central lifts modulo the full kernel automorphism group

Let $P$ be a central extension of $Q$ by a finite abelian group $K$
with $K\subseteq P'$. For a fixed $Q$ and $K$, the extensions correspond
to classes in $H^2(Q,K)$. The group $\operatorname{Aut}(K)$ acts freely
on the classes satisfying $K\subseteq P'$. Set $C$ to be the cyclic
group of order $\exp(K)$ with trivial action. The five-term sequence
gives a transgression $\operatorname{Hom}(K,C)\to H^2(Q,C)$ whose
kernel is the image of restriction from $\operatorname{Hom}(P,C)$.
Restriction is zero since $K\subseteq P'$, so transgression is
injective. By naturality, if an automorphism of $K$ fixes the extension
class then it fixes the transgression of every character $K\to C$.
It therefore fixes every character. The characters separate points
of $K$, so the automorphism is the identity.

For each type of $K$ of order $2^w$, the bound $2^{wE}$ for the
cohomology classes, where $E=\dim H^2(Q,\mathbb F_2)$, can thus be
divided by $|\operatorname{Aut}(K)|$ and rounded down. This bound
comes from the long exact sequences for a filtration of $K$ with
cyclic factors of order two. For elementary $K$, its injective
transgression gives the stronger Gaussian coefficient count.

For cyclic factors of $K$ with logarithmic orders $a_i$, its
endomorphism count is $2^{\sum_{i,j}\min(a_i,a_j)}$. An endomorphism
is invertible exactly when its reduction modulo two is invertible.
This reduction preserves the flag by cyclic orders. For each
logarithmic order $a$ of multiplicity $m_a$, the diagonal block
of size $m_a$ on the associated graded space is independently
uniform over all binary matrices of that size. The automorphism
count is therefore the endomorphism count times
$\prod_a|\operatorname{GL}(m_a,2)|/2^{m_a^2}$.

The grouped continuation count at larger excess uses this bound in
place of the previous division by the order of the reduction modulo
two. The same division applies when counting the derived layers
of a class-three or class-four seed with abelianization excess two,
logarithmic derived order eight and first commutator rank two. The
seed is split by whether the first commutator layer is elementary
or of type $C_4\times C_2$. All subsequent lifts preserve this first
layer because they quotient by subgroups of $\gamma_3$. In the
elementary case, every later layer remains elementary and the
rank-two projected cohomology estimate applies throughout the
chain. The earlier class-four seed proof gives this estimate with
abelianization excess two.
[Integer computation](full_kernel_lifts_m30.py) · [Grouping at larger excess](grouped_larger_excess_m29.md) · [Class-four seed](class_four_excess_two_m29.md)
