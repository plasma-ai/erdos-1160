# Rank-seven and rank-eight kernels at (m=22)

Let $g_d(2^n)$ count groups of order $2^n$ and Frattini rank $d$. At order $3\cdot2^{20}$, the contribution from ranks seven and eight to groups with a normal Sylow subgroup satisfies

$$
\sum_{d=7}^8g_d(2^{20})\bigl(2^d+|\mathrm{GL}(d,2)|_3\bigr)<2^{577}<g(2^{22}).
$$

The [integer computation](ranks_seven_eight_1048576.py) verifies that the corresponding sum is below $g(2^m)/4$ for every $22\le m\le28$, with $n=m-2$.

## Lifts along the derived subgroup

Use the [derived-quotient recurrence](order_24576.md). For a nonabelian group choose a central subgroup of order two inside the last nonzero lower central term. The quotient preserves Frattini rank $d$ and decreases the derived order exponent $k$ by one. Its class $c$ decreases by at most one. The first lower central rank $f=d(P'/\gamma_3(P))$ stays the same if the child has class at least three and decreases by at most one if the child has class two. Each lift of a profile is bounded by the size of the parent's second cohomology over $\mathbb F_2$. For a fixed seed and target order, the lift exponent is the maximum sum of those cohomology exponents along an allowed chain. Each parent has at most the stated number of children altogether, so the maximum over subsequent costs suffices at each step.

The [rank-one radical](radical_tensor_32768.md) and [alternating-pencil](s3_kernel_262144.md) bounds apply when the abelianization $A=P/P'$ is elementary abelian or $C_4\times C_2^{d-1}$. To see the second case, $\bigwedge^2 A$ is elementary abelian, of dimension $\binom d2$. The initial bracket induces a surjection from $\bigwedge^2 A$ to $L_2=\gamma_2(P)/\gamma_3(P)$. The successive layers $L_i$ for $i\ge2$ are elementary abelian by multilinearity and generation by the first layer. In particular $2A$ lies in the center of the associated graded Lie ring. Its quotient by $2A$ in degree one has elementary abelian layers with the same brackets in degrees at least two.

Putting $\bar A=(P/Z(P))^{\mathrm{ab}}$, each tensor factor $L_i\otimes\bar A$ in the Ellis--Wiegold inequality identifies with $L_i\otimes(\bar A/2\bar A)$. The defining maps $\Psi_i$ agree with the maps computed in the graded quotient just described. The radical and pencil image bounds therefore carry over, and the abelian multiplier factor is $2^{\binom d2}$ in both cases. Thus for class at least three and $n-d-k\le1$, we have

$$
\dim H^2(P,\mathbb F_2)\le
\begin{cases}
\binom{d+1}{2}+k&f=1,\\
\binom{d+1}{2}+4k-5&f=2.
\end{cases}
$$

[Rai, Proposition 2.1](https://arxiv.org/html/2301.09101)

## Seeding the recurrence

Use all rank-$d$ groups of order $2^{d+10}$ as seeds, along with abelian terminal groups of larger orders reached before a quotient chain arrives at $2^{d+10}$. For both ranks, the Frattini subgroup at the seed order has order 1024. Use the existing [rank-seven quotient count](rank_seven_262144.md) and [rank-eight count](rank_eight_262144.md). For the Frattini subgroup with center $C_2^6$, use the [refined multiplicity](lower_ranks_524288.md) $\sum_{r=0}^6({10\brack r}_2+13{7\brack r}_2)$ for each rank.

For seeds $P$ with $(k,c)=(10,3)$, count each width $f$ directly. Write $R=P/\gamma_3(P)$. The abelianization of $P$ is elementary abelian of rank $d$, so the two derived layers are elementary abelian of dimensions $f$ and $10-f$. They provide two successive central kernels starting with $C_2^d$. For a central elementary kernel $K\le\Phi(T)$, the transgression $K^*\to H^2(T/K,\mathbb F_2)$ is injective by the five-term sequence. Changing the basis of $K$ identifies injective maps with the same image. If the cohomology dimension of $T/K$ is at most $h$, the number of extensions up to isomorphism is at most ${h\brack \dim K}_2$. For this seed profile the bound is consequently

$$
{\binom{d+1}{2}\brack f}_2
{E(d+f,d,f,2,f)\brack 10-f}_2,
$$

where $E(n,d,k,c,f)$ denotes the cohomology exponent bound. The computation takes the maximum lift exponent over the other seeds, then adds each separate class-three contribution with its own lift exponent. At $n=20$ the maximum lift exponents for the other seeds are 225 and 171, respectively. The individual weighted bounds have base-two logarithms 572.083230 and 576.489707. Their sum has logarithm 576.556181.

~~~sh
python3 -B ranks_seven_eight_1048576.py
~~~
