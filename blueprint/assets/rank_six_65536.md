# Rank six at order 65536

Use the [rank-six recurrence](radical_tensor_32768.md) with one
additional profile restriction. Suppose the abelianization of a
2-group $P$ is elementary abelian of dimension $d$ and $P$ has
class three. Put $L_i=\gamma_i(P)/\gamma_{i+1}(P)$. Each $L_i$ is
elementary abelian, by multilinear generation by commutators from
$L_1$. Suppose $\dim L_2=2$. Then $\dim L_3\le5$, so
$\log_2|P'|\le7$.

Indeed the alternating bracket $B:L_1\times L_1\to L_2$ spans
$L_2$. Its map $\Psi:L_1^3\to L_2\otimes L_1$ sends
$(x,y,z)$ to $B(x,y)\otimes z+B(y,z)\otimes x+B(z,x)\otimes y$.
Kalithasan, Mavely and Thomas prove that the span of these
values has dimension at least $2d-5$ when $\dim L_2=2$.
Their graph argument selects two basis positions, and the
triples containing either position number at least
$2(d-2)-1$. The ordinary bracket $L_2\otimes L_1\to L_3$ is
surjective, and the Jacobi identity kills the image of
$\Psi$. Thus its rank is at most $2d-(2d-5)=5$.
[Kalithasan, Mavely and Thomas, Propositions 2.7 and 2.8](https://arxiv.org/html/2309.02793v6)

The [integer computation](rank_six_65536.py) uses the restriction
at every profile satisfying those hypotheses. The previous
multiplier loss from the commutator radical still applies
when the first derived rank is one. The resulting rank-six
contribution to the normal Sylow estimate at order 196608
is below $2^{293}$, including the weight
$2^6+|\mathrm{GL}(6,2)|_3=145$.
