# Neither-normal Sylow bounds after exponent 29

Let $N_m$ count groups of order $3\cdot 2^{m-2}$ with neither
Sylow subgroup normal. The coset action on the three Sylow
2-subgroups gives a quotient $S_3$ with kernel $P=O_2(G)$ of order
$2^{m-3}$. The [mod-two computation](s3_mod_two_bridge_m30.py) verifies
the following upper bounds. Here $H_m$ is the Higman lower bound
with rank $\lfloor(2m-1)/3\rfloor$.

| $m$ | Upper exponent ceiling for $N_m$ | Lower exponent for $H_m$ |
| --- | --- | --- |
| 30 | 1552.823 | 1611.583 |
| 31 | 1738.891 | 1792.583 |
| 32 | 1937.947 | 1982.583 |
| 33 | 2154.042 | 2190.583 |
| 34 | 2384.708 | 2411.583 |
| 35 | 2635.025 | 2642.583 |
| 36 | 2868.485 | 2893.583 |
| 37 | 3149.174 | 3158.583 |

The comparison is $128N_m<H_m$ throughout this range. The displayed
ceilings allow the use of the original elementary-layer recurrence.
Later refinements in the computation may lower them.

## Mod-two multiplier bound

The [earlier general-layer computation](s3_general_layers.py)
uses mod-two correction for first commutator ranks one through
three. Here the same correction is combined with the rank-four,
rank-five and [rank-six bounds](s3_rank_six_pencil.md) and the
equivariant layer counts.

At a quotient step write $|Q|=2^n$, $d=d(Q)$, $k=\log_2|Q'|$,
$s=n-d-k$, and $L_i=\gamma_i(Q)/\gamma_{i+1}(Q)$. Put $W=(Q/Z(Q))^{ab}$
and $\bar k=\sum_{i\ge2}d(L_i)$. The $t$th height of an abelian group
is the number of cyclic factors of order at least $2^{t+1}$. The
sum of its heights for $t\ge1$ is its logarithmic order less its
rank. For $W$, each positive height is at most $s$, because $W$
is a quotient of the abelianization of $Q$.

The tensor product $L_i\otimes W$ has one cyclic factor for each
pair of cyclic factors, with order the smaller of the two. Thus
its logarithmic order above the mod-two tensor dimension is
the sum of the products of their positive heights. The sum over
all $i$ is at most $s(k-\bar k)$. In the Ellis-Wiegold formula
the images of the maps $\Psi_i$ have size at least the size of
their mod-two images. Those images are computed by the same
graded Lie formulas in $L_i/2L_i$ and $W/2W$. The multiplier of
the abelianization has logarithmic order at most
$\binom d2+\binom s2$. Indeed the correction to $\binom d2$ is
the sum of the binomial coefficients of the positive heights,
whose sum of heights is $s$. [Rai, Proposition 2.1](https://arxiv.org/html/2301.09101#S2)

For first commutator rank two and class at least three, the
rank-two pencil argument in these mod-two tensor factors bounds
their contribution after the mod-two Jacobi deductions by
$4\bar k-5$ beyond $\binom{d+1}2$. Generation by degree one and
the graded Jacobi identity survive reduction. Since each nonzero
layer remains nonzero modulo two, the class hypothesis survives
as well. The original multiplier inequality divides by $2^k$
instead of $2^{\bar k}$. Restoring the terms gives

$$
\dim H^2(Q,\mathbb F_2)\le
\binom{d+1}2+\binom s2+4\bar k-5+(s-1)(k-\bar k).
$$

For $s\le5$ this is at most
$\binom{d+1}2+\binom s2+4k-5$, including the first commutator
layer of type $C_4\times C_2$. The rank-one, rank-three and
rank-four pencil bounds admit the same positive-height correction.
The computation maximizes over the possible values of $\bar k$. It
uses $\bar k\ge f+c-2$ when $f=d(L_2)$ and $c$ is the class,
and $\bar k\ge k/(1+\lfloor s/2\rfloor)$ by the layer exponent
bound below. The [rank-five pencil](s3_rank_five_pencil.md)
supplies its own mod-two correction.

## Equivariant whole layers

The separate [full-layer recurrence](s3_early_bridge.py) counts
the types of abelian kernels, including ones of exponent greater
than two. Removing the entire last lower central layer gives a
central extension in the 2-kernel and gives an action of $S_3$
on the removed layer. A bracket of two different cyclic generators
of the abelianization has order at most the smaller of their
orders. The excess bound makes this at most
$2^{1+\lfloor s/2\rfloor}$. These brackets generate the first
commutator layer. The same exponent bounds all later layers by
generation.

For a quotient $G_0$ of the full group, write $Q=O_2(G_0)$ and
let $K$ be the layer being attached. If $K$ is elementary, the
restriction term in the extension cohomology spectral sequence
is bounded by $\operatorname{Hom}_{S_3}(K^*,H^2(Q,\mathbb F_2))$.
Write $h_0,h_1$ for the fixed dimension and moving multiplicity
of the three-cycle on $H^2(Q,\mathbb F_2)$, and $R$ for the
rank of the reflection minus one on its fixed part. For $K$
with corresponding parameters $(v,b,e)$, the Hom dimension is

$$
(v-e)h_0 + b h_1 -(v-2e)R.
$$

The fixed part decomposes as copies of the trivial module and
copies of the two-dimensional Jordan block. A homomorphism
from a trivial copy gives the invariant dimension $h_0-R$.
A homomorphism from a Jordan block gives dimension $h_0$.
The semilinear moving module contributes $b h_1$ by descent
from $\mathbb F_4$.

Let $d-2a$ be the fixed dimension on $Q/\Phi(Q)$ and let $j$
be its reflection rank. The two remaining terms
$H^1(S_3,H^1(Q,K))$ and $H^2(S_3,K)$ together contribute at
most $(v-2e)(d-2a-2j+1)$. In the first term the tensor
products involving a fixed Jordan block are projective after
restricting to the fixed summand of $C_3$. On a product of two
moving copies, the $C_3$-fixed part is $\mathbb F_4$ with the
reflection acting by conjugation, which is again a projective
$C_2$ block. The remaining pairs of trivial copies give the
stated contribution. The second term has one bit per trivial
copy. This uses the Hochschild-Serre filtration associated to
$Q\lhd G_0$.

For the integer maximization of the Hom dimension, inflation
from $Q/\Phi(Q)$ loses at most $s+f$ dimensions, where
$f=d(L_2)$. If $b_0$ moving copies are lost, the fixed part
has loss at most $s+f-2b_0$. Thus the known inflation lower
bounds for $h_0,h_1,R$ can be used together. The constraint
$h_0+2h_1\le\dim H^2(Q,\mathbb F_2)$ leaves a linear maximum
at one of the two extreme integer allocations of $h_0,h_1$.

For a non-elementary type $K$, first use the elementary
action estimate on $K/2K$. Filter $2K$ by simple modules and
bound the rest through the exact sequence. A two-dimensional
simple layer contributes no more per bit than half its
cohomology dimension, rounded up. It remains to account for
action lifts and coefficient automorphisms. Fix a type on
$K/2K$ and one flag of cyclic heights. The number of
conjugates of this action preserving the flag is
the order of its flag stabilizer times the number of stable
flags divided by the order of the action centralizer. This
follows by counting pairs of a conjugate action and a stable
flag. Lifts to $K$ cost at most $2^{r(w-r)}$, with
$r=d(K)$ and $w=\log_2|K|$. Indeed there are at most
$|J|/|C_J(\alpha)|$ lifts of the order-three action
and at most $|C_J(\alpha)|$ compatible reflection lifts,
where $J$ is the kernel on $K/2K$. The order of $J$ is at most
$2^{r(w-r)}$ by prescribing the values on generators.

An automorphism fixing both the action and its cohomology
class acts trivially on $K/2K$ by the injective transgression
$\operatorname{Hom}(K,\mathbb F_2)\to H^2(Q,\mathbb F_2)$.
The reduction of $\operatorname{Aut}(K)$ is the full cyclic-height
flag stabilizer. Thus each orbit of the action and extension
pairs has at least that size. This cancels the flag-stabilizer
factor above. The computation bounds the number of stable flags
by the number of all flags, multiplies by the lift allowance
and the cohomology bound, and divides by the order of the
elementary action centralizer. This is an integer estimate
for group isomorphism types because every lifted group is
represented by a pair.

At an abelian seed one can use the same cyclic-height
flags to normalize the induced action on $P/2P$.
Conjugacy of order-three lifts follows as above and the
reflection lifts cost at most $2^{d(P)(n-d(P))}$. Its square
has at most $2^{d-2a-j+n-d}$ choices since its reduction lies
in the common fixed space. At excess one the only nontrivial
height is a codimension-one flag, whose number of stable
choices is $2^{d-2a-j}-1$. The reflection lift difference
then commutes with the order-three action and takes values
in the one-dimensional fixed group $2P$, allowing
$2^{d-2a}$ instead of $2^d$ lifts.

In the elementary class-two estimate, the possible relation
kernels are invariant under the whole $S_3$ action. Counting
them on the dual module turns the prescribed codimension
into a dimension count. On the fixed part, an invariant
space of dimension $v$ and reflection rank $e$ has one
$e$-dimensional image under the reflection minus one and
one $(v-e)$-dimensional intersection with its kernel.
For fixed ambient dimension $h$ and rank $R$, the count is

$$
\binom{R}{e}_2\binom{h-R-e}{v-2e}_2 2^{e(h-R-v+e)}.
$$

The first factor chooses the image, the second chooses the
intersection containing it, and the last counts lifts of the
image as a graph. On the moving part, reflection invariance
restricts the Gaussian count to the descended $\mathbb F_2$
subspaces. The extension marking factor is the established
one from the previous class-two count.

From the directory containing this file, run

~~~sh
python3 -B s3_mod_two_bridge_m30.py
~~~
