# Normal Sylow contributions at ranks eleven through twenty-three

Let $P$ be a Sylow 2-subgroup of a group of order $3\cdot2^{23}$.
For groups with one normal Sylow subgroup, the isomorphism type of $P$
has weight at most $2^d+|\operatorname{GL}(d,2)|_3$, where $d=d(P)$.
The count at rank eleven is below one sixteenth of the Higman lower
bound with parameters $(16,9)$ at exponent $25$. The count at rank
twelve is below $2^{-18}$ times that lower bound, and the sum at ranks
thirteen through twenty-three is below $2^{-9}$ times that lower bound.

## Rank-one elementary Frattini actions

An elementary abelian image $U$ acting on $E=C_2^{10}$ whose
nonidentity elements have rank-one difference from the identity
has at most two conjugacy types at each image rank $s$.
Indeed, two commuting rank-one square-zero maps $A$ and $B$ with
different images must satisfy $AB=BA=0$, since the common map
has its image in two distinct lines. If the images agree, the
square-zero condition again makes both products zero. It follows
that the differences from the identity form a linear subspace
of rank-one maps, including the zero map.

If two nonzero tensors $u\otimes\lambda$ and $v\otimes\mu$ have
different images, their sum has rank two unless $\lambda=\mu$.
For any third nonzero tensor, its image differs from at least
one of these two images, so it has the same functional as both.
Thus the whole subspace has a common image or a common functional.
In the common-image case the space of functionals is a subspace
of the annihilator of that line. In the common-functional case
the space of images is a subspace of its kernel. The corresponding
linear stabilizers are transitive on subspaces of a fixed dimension
in each case. Both dimensions are at most nine.

In the exponent-ten abelian Frattini bound, replace
the image count for the bucket of rank-one involutions by $18$.
The cohomology exponent for its actions is
$9\binom d2+8d$, as in the existing involution-profile proof.
The remaining buckets still use the previous counts. For $d=11$,
this lowers the exponent of the seed bound at order $2^{21}$
from $621.861173$ to $616.176279$. For $d=12$, it lowers the
exponent at order $2^{22}$ from $728.832879$ to $713.187922$.

## Selective direct counts along the central quotient chain

Use the tracked rank-eleven derived central quotient profile
notation $(n,k,c,f)$, with $k=\log_2|P'|$, class $c$, and first
commutator rank $f$. The chain used in earlier finite comparisons
decreases $n,k$ by one while leaving $d$ fixed until an abelian
group is reached. Use the minimum of the tracked cohomology
estimates in `rank_ten_4194304.extension_exponent` for each lift.
Stop at the first occurrence, when going down the chain, of one
of the following profiles.

- At $(22,11,3,4)$ and $(21,9,3,3)$, the abelianization has at
  most one cyclic factor of order four, with all other factors
  of order two. The lower central layers are elementary abelian
  by the multilinear commutator pairing. Successive removal of
  the two elementary abelian layers gives the direct bound
  $\genfrac{[}{]}{0pt}{}{66}{f}_2
  \genfrac{[}{]}{0pt}{}{E(d+s+f,d,f,2,f)}{k-f}_2$ with
  $s=n-d-k$ and $E$ the lift exponent. Each Gaussian factor
  counts the subspace of cohomology obtained by transgression
  from the corresponding Frattini kernel. The same argument is
  used in the tracked rank-nine class-three quotient bound.
- At $(21,10,3,4)$, first note that $\Phi(P)=P'$ is abelian
  and has exponent at most four. The commutator factors
  $P'/\gamma_3(P)$ and $\gamma_3(P)$ are both elementary abelian.
  For non-elementary Frattini groups, sum the earlier exponent-four
  profile bounds. For elementary Frattini groups, the action
  differences are maps from the four-dimensional quotient by
  $\gamma_3(P)$ to that six-dimensional central space. The
  number of these maps of rank at most $r$ is
  $1+\sum_{i=1}^r\genfrac{[}{]}{0pt}{}{6}{i}_2
  \prod_{j=0}^{i-1}(2^4-2^j)$. Apply the earlier top-rank
  involution bucket calculation with this smaller list. Bases
  may be chosen taking $\gamma_3(P)$ to a fixed six-dimensional
  coordinate space. The class is three, so the action image in
  this elementary case is nontrivial.

Every ordinary chain reaching exponent $21$, with these profiles
excluded, costs at most $256$ bits for the two lifts. The computation
also includes chains that first reach an abelian group above
exponent $21$. The exact weighted sum over all branches is below
$2^{885}$ and its base-two logarithm is $884.860311$.

## The rank-twelve lift

Every nonabelian rank-twelve group of order $2^{23}$ has a central
subgroup of order two in the last nontrivial lower central layer.
Its quotient has rank twelve and order $2^{22}$. The same profile
cohomology bounds allow at most $2^{145}$ extensions per such quotient.
Multiply by the improved seed bound at exponent 22, add the count of
abelian groups of order $2^{23}$ and rank twelve, and apply the Sylow
weight. The resulting weighted bound has base-two logarithm $871.567435$.

## The higher ranks

At rank thirteen, the exponent-ten Frattini bound applies directly
with quotient dimension thirteen. At rank fourteen, use the
earlier order-$2^9$ Frattini calculation with quotient dimension
fourteen. For ranks fifteen through twenty-three the Frattini order
is at most $2^8$. Use the same parameterized small-Frattini counts
and rectangular shear orbit bounds used at exponent $22$.
The high-rank weighted subtotal is below $2^{881}$, with
base-two logarithm $880.928484$.

Run the exact computations from the directory containing this file.

These commands use [`normal_rank_eleven_m25.py`](normal_rank_eleven_m25.py), [`normal_high_rank_m25.py`](normal_high_rank_m25.py).

~~~sh
python3 -B normal_rank_eleven_m25.py
python3 -B normal_high_rank_m25.py
~~~
