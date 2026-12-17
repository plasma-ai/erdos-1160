# A commutator bound for Frattini rank six at order 32768

The [integer computation](radical_tensor_32768.py) bounds the number of rank-six groups of order 32768. After multiplying by the normal-Sylow action factor $2^6+|\mathrm{GL}(6,2)|_3$ for order 98304, the contribution is below $2^{241}$. The recurrence is the one from the [order-49152 proof](order_49152.md) with the following additional cohomology estimate.

Let $P$ be a 2-group of order $2^n$, Frattini rank $d$, and class $c\ge3$. Suppose $P/P'$ is elementary abelian and $P'/\gamma_3P$ has rank one. Write $k=\log_2|P'|$, let $Z=Z(P)$, and put $W=(P/Z)^{ab}$ of dimension $\delta$ over $\mathbb F_2$. All graded terms $L_i=\gamma_iP/\gamma_{i+1}P$ of the lower central series are elementary abelian, since $L_1=P/P'$ is elementary abelian and generates the associated graded Lie ring. Thus $L_2$ has dimension one.

The commutator form $\omega$ on $L_1$ with values in $L_2=\mathbb F_2$ factors through $W$ since central elements commute. This alternating form has rank exactly two. If it had rank at least four, every $z\in L_1$ would admit $x,y$ orthogonal to $z$ and satisfying $\omega(x,y)=1$. Indeed the restriction to the orthogonal space of one vector in a symplectic quotient of dimension at least four has rank at least two. If $a$ is the nonzero element in $L_2$, the Jacobi identity would then give $[a,z]=0$. This for every $z$ would imply $L_3=0$, contrary to $c\ge3$.

Let $U$ denote the radical of $\omega$ in $W$, of dimension $\delta-2$. For any element of $U$, a lift to $L_1$ commutes in the graded Lie algebra with all of $L_1$. By Jacobi it commutes with all iterated brackets in $L_1$. In the Ellis–Wiegold map $\Psi_i$ into $L_i\otimes W$, take its last argument in $U$. Every term except the one with this argument in the tensor factor vanishes, since they have that argument in an iterated commutator. The remaining term has its first factor a simple commutator of weight $i$. These commutators span $L_i$, so the image of $\Psi_i$ contains $L_i\otimes U$. Consequently
$$
\prod_{i=2}^c|\operatorname{Im}\Psi_i|
\ge 2^{(\delta-2)\sum_{i=2}^c\dim L_i}
=2^{(\delta-2)k}.
$$
[Ellis–Wiegold inequality and the maps $\Psi_i$, via Rai, Proposition 2.1](https://arxiv.org/html/2301.09101)

The tensor order bound in that inequality is $2^{\delta k}$, and the multiplier of $P/P'$ has order $2^{\binom d2}$. The inequality divides their product by $|P'|=2^k$ and by the lower bound on the product of the $\Psi_i$ image orders. Thus
$$
|M(P)|\le 2^{\binom d2+k}.
$$
The universal coefficient sequence adds at most $d$ to the exponent for $H^2(P,\mathbb F_2)$. In the rank-six recurrence apply the minimum of the previous tensor exponent and the resulting new exponent $\binom{d+1}2+k$ whenever $n=d+k$, $c\ge3$ and $d(P'/\gamma_3P)=1$. Otherwise the previous bound suffices for that recurrence.
