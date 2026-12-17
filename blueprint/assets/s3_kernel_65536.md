# Counting the neither-normal case at order 393216

Write $393216=3\cdot2^{17}$. If neither Sylow subgroup is normal, the
coset image is $S_3$, with kernel $P$ of order $2^{16}$, and the
three-cycle acts nontrivially on $P$. Apply the
[chief-factor recurrence](s3_kernel_16384.md), using the
[sharpened tensor bounds](radical_tensor_32768.md) for the dimensions
of $H^2(Q,\mathbb F_2)$ at each intermediate quotient $Q$ of $P$.

The dimension loss under inflation can also be sharpened. In the notation
of the recurrence, let $|Q|=2^n$, $V=Q/\Phi(Q)=C_2^d$, $|Q'|=2^k$,
and $v=d(Q'/\gamma_3(Q))$. The five-term exact sequence bounds the
kernel of
$$
H^2(V,\mathbb F_2)\longrightarrow H^2(Q,\mathbb F_2)
$$
by the invariant homomorphisms $H^1(\Phi(Q),\mathbb F_2)^Q$.
Restriction to $Q'$ sends these homomorphisms into
$\operatorname{Hom}(Q'/\gamma_3(Q),\mathbb F_2)$, because
$[Q,Q']\le[Q,\Phi(Q)]$. This image has dimension at most $v$.
The restriction kernel factors through $\Phi(Q)/Q'$ of order
$2^{n-d-k}$ and has dimension at most $n-d-k$. Thus the inflation
kernel has dimension at most $n-d-k+v$. Use this integer in place
of $n-d$ in the two symmetric-square losses of the recurrence.
The same bound applies to both irreducible chief-factor types.
The inflation map and the invariant homomorphism space are equivariant
under the $S_3$ action, so the arguments bounding the fixed and
nontrivial dimensions of its image are unchanged.

The [integer computation](s3_kernel_65536.py) sums over all profiles at
$n=16$ and gives a strict upper bound below $2^{352}$. The two most
heavily charged profiles before sharpening had $d=10$, $k=6$, $v=2$,
and classes 3 and 4. In these profiles the inflation loss bound is
two in place of six.
