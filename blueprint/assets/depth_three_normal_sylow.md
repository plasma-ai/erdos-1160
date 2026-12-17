# A depth-three count for odd cofactors three and five

For a finite 2-group $P$ define $P_1=P$ and
$P_{j+1}=P_j^2[P_j,P]$. The count in this note allows every kernel
with $|P_3|=2$, including kernels with noncentral Frattini subgroup.

Let $T(m)$ count isomorphism classes of groups of order $2^nq\le2^m$,
where $q\in\{3,5\}$, at least one Sylow subgroup is normal, and the
Sylow 2-subgroup $P$ satisfies $|P_3|=2$. Then for every $m\ge21$,
$$
T(m)<g(2^m)/4.
$$

## Counting kernels with a fixed rank

Let $P$ have order $2^{d+w+1}$ and Frattini rank $d$, so that $w$ is
the dimension of $P_2/P_3$. Since $P_3$ is normal of order two, it
is central and $P_4=1$. Use the free rank-$d$ group in this variety,
namely the free group on $d$ generators modulo its fourth term in the
series, and write $F$ for this quotient. The quotient $V=F/F_2$ has
dimension $d$, and $U=F_2/F_3$ has dimension $D=d(d+1)/2$. The square
and commutator symbols span $U$ since $F/F_3$ has central elementary
abelian Frattini subgroup. They are independent by the class-two
construction on $V\times U$ with the bilinear cocycle
$$
(v,v')\longmapsto \sum_i v_iv'_i s_i+\sum_{i<j}v_iv'_j c_{ij},
$$
where the $s_i,c_{ij}$ are formal basis vectors of $U$.

The group $F_3$ is central elementary abelian by definition of $F$.
For any $a\in F_2$, the map $x\mapsto[a,x]$ is a homomorphism into
$F_3$ because all its values are central. It vanishes on squares and
commutators, so $F_2$ is abelian. Its square map consequently gives a
linear map from $U$ to $F_3$. Its bracket with $F$ factors through a
bilinear map $U\times V\to F_3$. These two maps generate $F_3$, so $F$
is finite.

Every marked $P$ is a quotient of $F$ by a normal subgroup $N\le F_2$,
since a marked minimal generating set maps to a basis of the Frattini
quotient of $P$. The space $N\cap F_3$ is the kernel of a nonzero
functional $\ell$ on $F_3$. Put $N_2=NF_3/F_3\le U$, with codimension
$w$. The map $N_2\times V$ must have all bracket values killed by $\ell$
and the squares of $N_2$ must be killed by $\ell$. In the quotient
$F/\ker\ell$, the preimage of $N_2$ is abelian. The possible images of
$N$ are complements to the kernel of order two in that preimage.
If a complement exists, they form a set of size $2^{D-w}$, since any
other complement is its graph against a homomorphism to the kernel.
Counting all possible markings gives an upper bound on isomorphism classes.

## Counting the degree-three functional

For a fixed $\ell$, let $h$ be the rank of the bracket pairing
$U\times V\to\mathbb F_2$ induced by $\ell$. Let $R\le V$ be its right
radical of dimension $d-h$. Choose a basis adapted to $R$. Lifts of the
basis generate $F$ because they generate its Frattini quotient.

The triple commutator form $\tau(x,y,z)=\ell([[x,y],z])$ is trilinear,
alternating in the first two arguments and satisfies the Jacobi identity.
These are the graded commutator identities, which here follow from the
commutator product identities and the Hall-Witt identity because $F_3$
is central and $F_2$ is abelian. Also $\tau(x,y,z)=0$ for $z\in R$.
On a complementary subspace of dimension $h$, the number of free
coefficients is at most
$$
h\binom h2-\binom h3=(h^3-h)/3.
$$
Each unordered triple of distinct basis vectors gives a separate Jacobi
equation. With one basis vector in $R$ the Jacobi identity makes the two
remaining arguments symmetric, giving $(d-h)\binom{h+1}2$ further
coefficients. Terms with two basis vectors in $R$ vanish by Jacobi.

Write $\sigma:U\to\mathbb F_2$ for evaluation of the square map against
$\ell$. The identity
$[x^2,y]=[x,y]^2[[x,y],x]$ in $F$, with central triple commutators,
determines $\sigma([x,y])$ from $\tau$ whenever $y\in R$. Thus the square
values on commutator symbols take at most $\binom h2$ extra coefficients.
The square symbols in $U$ contribute at most $d$ more. The pair
$(\tau,\sigma)$ determines $\ell$, since the bracket values of the square
symbols in $U$ follow from the same identity. The number of possible
functionals of bracket rank $h$ is therefore at most
$$
{d\brack h}_2 2^{(d-h)\binom{h+1}2+(h^3-h)/3+\binom h2+d}.
$$
When $h=0$, there are at most $2^d-1$ nonzero functionals, and $N_2$ has
to lie in the kernel of the nonzero square map $\sigma$.

Write ${i\brack j}_2$ for a Gaussian binomial coefficient. When $h>0$,
the left radical of the bracket pairing has dimension $D-h$. The number
of valid candidates for $N_2$ is at most ${D-h\brack w-h}_2$, with
zero possibilities if $w<h$. For $h=0$ the square condition gives at
most ${D-1\brack w-1}_2$ candidates. Multiplying by $2^{D-w}$ gives the
explicit kernel count used in the computation.

## Summing the normal Sylow cases

When the Sylow $q$-subgroup is normal, Schur-Zassenhaus gives a split
extension. Its action is a homomorphism from $P$ to the cyclic group of
order $q-1$, with at most $(q-1)^d$ choices. When the Sylow 2-subgroup is
normal, the extension also splits and conjugation in its automorphism
group places the odd action in a fixed Sylow $q$-subgroup. The kernel of
the action of $\operatorname{Aut}(P)$ on $P/\Phi(P)$ is a 2-group, by the
Burnside basis theorem. Thus the number of these choices is at most
$|\mathrm{GL}(d,2)|_q$, the $q$-part of the order of the linear group.
The union of both cases contributes at most $(q-1)^d+|\mathrm{GL}(d,2)|_q$
times the kernel count. The computation uses this expression exactly.

For $21\le m\le39$ the [exact computation](depth_three_normal_sylow.py)
compares four times the sum with the Higman lower bound. It also
bounds the sum of both cases for all $d+w\le27$ by $2^{1600}$.

For the larger dimensions put $k=d+w$. Using
${i\brack j}_2\le4\cdot2^{j(i-j)}$, the logarithm of the kernel count
at fixed $h>0$ is at most $(D-w)w+\Delta_h$, where
$$
\Delta_h=-(h-1)(D-w)+h(d-h)+(d-h)\binom{h+1}2
+(h^3-h)/3+\binom h2+d+4.
$$
Here $\Delta_1=3d+2$. As a polynomial in $h$, its derivative is
$-(h-d)^2/2-2h+d+w-5/6$, bounded above by $w-d+7/6$. Hence
$$
\Delta_h\le3d+2+d\max(0,w-d+7/6).
$$
For $h=0$, the logarithm is at most $(D-w)w+d+2$.

Writing $z=d-2w$, the marked class-two exponent satisfies
$$
(D-w)w-2k^3/27=-z^2(3k+z)/54+z(k-z)/6\le k/8.
$$
For nonnegative $z$, bound the quadratic in $z$ by its maximum.
For negative $z$ the correction is nonpositive. If $w\le d-2$ the
extra maximum in the bound on $\Delta_h$ vanishes. If $w\ge d-1$ and
$k\ge28$, then $-2k\le z\le-k/3$. Both summands in the correction
increase with $z$ on this interval. At $z=-k/3$ their sum is
$-4k^3/729-2k^2/27\le-k^3/243-k^2/18$. The extra term in $\Delta_h$ is at most
$k^2/8+7k/6$, using $d(w-d)=d(k-2d)\le k^2/8$. The negative correction
covers this extra term for $k\ge28$, as verified in the computation.

In both cases the normal-Sylow action factor is at most $2^{2d+1}$.
For this, $|\mathrm{GL}(d,2)|_q$ has base-$q$ logarithm at most
$q d/((q-1)\operatorname{ord}_q(2))$ by the valuations of $2^j-1$
and the factorial valuation bound. This is at most $3d/4$ for $q=3$
and $5d/16$ for $q=5$. The combined logarithm at each fixed profile
is at most $2k^3/27+(41/8)k+3$.

The order constraint gives $k\le m-3$ for both primes. There are at
most $2m^3$ choices of the two primes and the dimensions $k,d,h$.
For $m\ge40$, $3\log_2m\le m/2$, and the logarithm of the contribution
over $k\ge28$ is at most
$$
2(m-3)^3/27+(41/8)(m-3)+4+m/2.
$$
The computation verifies that this is below $J(m)-3$ for all $m\ge40$. Here $J(m)=2m^3/27-4m^2/9+2m/9-2$ is the Higman lower exponent. The same comparison holds for $k\le27$ using the finite sum above. This proves the cumulative inequality. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)
