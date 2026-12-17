# Rank-nine Sylow kernels at order 2097152

The [integer computation](rank_nine_2097152.py) bounds the rank-nine contribution to groups of order $3\cdot 2^{21}$ with a normal Sylow subgroup. The contribution is below $2^{671}$ and below one eighth of the Higman lower bound for $g(2^{23})$.

## Counting class-three quotients

For a rank-nine group $P$ of order $2^n$, put $k=\log_2|P'|$ and $s=n-9-k$. Suppose $P$ has class three and $s\in\{0,1\}$. Its abelianization $A$ is $C_2^9$ or $C_4\times C_2^8$, respectively. In either case $\bigwedge^2 A$ is elementary abelian, so $P'/\gamma_3(P)$ is elementary abelian by the commutator pairing. Its rank is $f$, and $\gamma_3(P)$ is elementary abelian of rank $k-f$ by the induced pairing with $A$. The two groups are successive central kernels in the chain from $P$ to $A$.

For each central elementary kernel $K\le\Phi(T)$, transgression gives an injective map $K^*\to H^2(T/K,\mathbb F_2)$. Two injective maps with the same image differ by a basis change of $K$ and give isomorphic groups. Thus for a fixed quotient with second cohomology of dimension at most $h$, the number of groups is bounded by the Gaussian coefficient with parameters $h$ and $\dim K$. Here $\dim H^2(A,\mathbb F_2)=45$ in both cases, by universal coefficients. The count is at most

$$
{45\brack f}_2{E(9+s+f,9,f,2,f)\brack k-f}_2,
$$

where $E(n,d,k,c,f)$ denotes the cohomology exponent bound.

These class-three groups have abelian Frattini subgroup. The derived subgroup is abelian by $[\gamma_2(P),\gamma_2(P)]\le\gamma_4(P)=1$. When $s=0$, it equals $\Phi(P)$. When $s=1$, choose $x$ lifting an element generating the $C_4$ factor of $A$. Then $\Phi(P)=\langle P',x^2\rangle$. For each $y\in P'$, the commutator $[y,x]\in\gamma_3(P)$ is central and has order at most two, so $[y,x^2]=[y,x]^2=1$. Consequently at $n=19$ the direct count can also be capped by the abelian Frattini branch of the [rank-nine seed bound](rank_nine_524288.md).

## Counting along the quotient chain

Use the [derived central quotient chain](ranks_seven_eight_1048576.md) with the minimum of its cohomology estimates and the [three-dimensional pencil estimates](s3_rank_three.md). Along the chain from order $2^{21}$, stop upon reaching the first class-three quotient of slack zero or one at exponent 20 or 19. Its count is the direct estimate above, and all later lift costs along the reverse chain follow the profile recurrence without passing through another such quotient. If no such quotient is encountered, the ordinary rank-nine count at exponent 19 supplies the seed, with a maximum of 192 bits for the two lifts. The remaining branches arise from an abelian terminal group at exponent 20 or 21 and are included by the abelian partition count.

The integer sum times the normal-Sylow action factor $2^9+|\mathrm{GL}(9,2)|_3=755$ has base-two logarithm $670.448440$. The Higman lower bound with quotient dimension 15 and Frattini dimension 8 has logarithm $674.578150$.

~~~sh
python3 -B rank_nine_2097152.py
~~~
