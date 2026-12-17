# Central quotients at order 131072

Let $P$ be a group of order $2^{17}$ and Frattini rank $d$, with
$2\le d\le8$. Conjugation by $P$ on the nontrivial subgroup $\Phi(P)$
has even orbit sizes away from its fixed points. The number of
fixed points is even and includes the identity, so $\Phi(P)$
contains a central subgroup $Z$ of order two. The quotient
$Q=P/Z$ has order $2^{16}$ and rank $d$ since
$\Phi(Q)=\Phi(P)/Z$. The number of possible groups for a fixed
quotient is at most $|H^2(Q,C_2)|$, which counts the central
extensions with this kernel and quotient.

The [tensor estimate](order_24576.md#sharper-tensor-product-count-for-2-groups)
and its [commutator-radical refinement](radical_tensor_32768.md)
bound the dimension of $H^2(Q,C_2)$ for each possible profile of $Q$.
Write $k=\log_2|Q'|$, let $c$ be the nilpotency class, and let $v$
be the Frattini rank of $Q'/\gamma_3(Q)$. The
[profile restrictions](order_49152.md#one-sylow-subgroup-normal)
hold at each $d$. If $Q/Q'$ is elementary abelian and $(c,v)=(3,2)$,
then the [Jacobi argument](rank_six_65536.md) gives $k\le7$.
The bracket from $L_2\otimes L_1$ onto $L_3$ has a kernel of
dimension at least $2d-5$, because two independent alternating
forms have two different leading wedge monomials, with shadows
of size $d-2$ intersecting in at most one monomial.
The domain has dimension $2d$, so $\dim L_3\le5$.

The [program](central_quotient_131072.py) maximizes the cohomology
exponent over the remaining profiles. For ranks two through eight
the maxima are $17,31,42,51,59,66,72$. Multiply each $2$-power
by the corresponding [quotient count](order_196608.md).
The unique rank-one group is cyclic.
