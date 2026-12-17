# Rank-thirteen normal Sylow contribution at order 50331648

The [integer computation](normal_rank_thirteen_m26.py) bounds the groups
of order $3\cdot2^{24}$ with at least one normal Sylow subgroup and a
Sylow 2-subgroup of rank thirteen. The bound has base-two logarithm
$996.896429$ and is below $2^{-9}$ times the Higman lower bound at
parameters $(17,9)$.

## Frattini actions when the kernel has one factor of order four

Take $F=C_4\times C_2^8$, let $U=\Omega_1(F)$ be the subgroup of
elements of order at most two, and let $L=2F\subset U$. Write
$\epsilon:F\to F/U\cong\mathbb F_2$ for the quotient. The group
of automorphisms fixing $U$ pointwise consists of the maps
$g_u(v)=v+\epsilon(v)u$ with $u\in U$. Indeed, the image of a
generator of the $C_4$ factor must be in its coset modulo $U$,
and each such choice extends uniquely. These maps compose by
addition of their parameters. The restriction of $\operatorname{Aut}(F)$
to $U$ is the full stabilizer of $L$, as one can fix the generator of
the order-four factor and send the eight involutory generators to
the desired independent images modulo $L$. Conjugation on the maps
$g_u$ acts on their parameter $u$ by this restriction.

For each dimension from one through nine, the stabilizer of $L$
has at most two orbits on subspaces of that dimension, according to
whether the subspace contains $L$. When the action image has
dimension $r$, basis change on the elementary abelian Frattini
quotient makes all surjections onto that image equivalent. Thus
there are at most 18 action types for nontrivial subgroups fixing
$U$ pointwise.

In the Frattini-1024 profile table, the 510 automorphisms having
profile $(9,1,1)$ together with the unique automorphism having
profile $(9,1,0)$ and the identity are precisely the 512 maps
$g_u$. Here the profile records the logarithmic order of the
fixed subgroup in $U$ and the images of $g-1$ and $g+1$.
The term for the first profile has cohomology exponent
$9\binom d2+8d$. Replace its previously used subgroup bound
`involution_bound(512,d)-1` by 18, leaving the separate term for
the second profile.

## Rank-two actions on an elementary Frattini subgroup

For an elementary $F=C_2^{10}$, keep the rank-one conjugacy
refinement used at exponent 25. Suppose the maximum rank of a
difference from the identity in the action image is two. Normalize
one such difference $A$ using a basis for which $F=I\oplus W\oplus K$,
where $I=\operatorname{im} A$, $W$ has dimension six, $K$ has
dimension two, and $A:K\to I$ is the identity in the chosen
coordinates. Any other difference $B$ commutes with $A$ and
has the block form

$$
B=\begin{pmatrix}P&Q&R\\0&S&T\\0&0&P\end{pmatrix}.
$$

The square-zero block $P$ has rank zero or one. In the rank-one
case there are three choices for $P$. Choose a basis of $K$ with
one vector in its image line. The column of $B$ at the other vector
has a nonzero $K$ component, and $B(I)$ gives the image line of
$P$ inside $I$. Since $B$ has rank at most two, every other column
belongs to that line. There are at most $2^7$ possibilities for
the columns at the six vectors of $W$ and the first of $K$, and
$2^8$ for the remaining column once its $K$ component is fixed.

If $P=0$, put $C=A+B$, which has rank at most two because
$AB=0$ and it is the difference for the product of the two actions.
The images of $B$ and $C$ have the same projection modulo $I$.
If its dimension is zero, $B$ maps into $I$ and kills $I$, with
at most $2^{16}$ choices. If its dimension is two, the two images
are transverse since their sum contains $I$ and projects onto two
more dimensions. Then $B$ factors through $K$, again with at most
$2^{16}$ choices. The factorization also covers projected dimension
one when either image has rank less than two. Otherwise the two
images are distinct planes inside $I+J$ for a line $J\subset W$.
There are at most $63\cdot6\cdot5$ choices of $J$ and ordered
planes. The images meet in a line, which contains all $B(W)$.
Since $B$ kills $I$ and $B^2=0$, projection of its image onto $J$
forces $B(J)=0$. For each of the two generators $x$ of $K$,
the conditions $B(x)\in\operatorname{im}B$ and
$B(x)+A(x)\in\operatorname{im}C$ allow at most two choices.
The total for these plane pairs is at most $63\cdot6\cdot5\cdot2^7$.

Hence there are at most $N=3\cdot2^{15}+2^{17}+63\cdot6\cdot5\cdot2^7$
possible differences $B$. For image rank $s$, the number of
representatives containing the fixed element $1+A$ is at most
$N^{s-1}/\prod_{i=1}^{s-1}(2^s-2^i)$ by counting ordered bases
beginning with $1+A$. Sum over $1\le s\le d$ and use the existing
cohomology bound of $8\binom d2+6d$ for this bucket.

## Involution profiles for two exponent-eight Frattini groups

The two partitions $C_8\times C_2^7$ and $C_8\times C_4\times C_2^5$
have exact profile tables in [`order_eight_frattini_profiles.txt`](order_eight_frattini_profiles.txt).
The [C++ generator](order_eight_frattini_profiles.cpp) uses the same Sylow 2-subgroup of the automorphism
group as the exponent-1024 involution count. For the elementary
direct factor, write the difference from the identity as $D$ and
choose a square-zero representative of its rank. The other blocks
range over all allowed values. Conjugacy under the general linear
group of the elementary factor gives the same count and profile
distribution for each square-zero matrix of a given rank. Multiply
the distribution for the representative by the number of such
matrices in the upper unitriangular group.

The generator calculates the three profile coordinates from the
orders of the images of $g-1$ on $F[2]$, $g-1$ on $F$, and $g+1$ on
$F$. To count an image, process the cyclic coordinates of its
generators in order. At a given coordinate, a pivot of minimum
2-adic valuation generates the projected image. Subtract multiples
of the pivot to remove that coordinate from the other generators
and multiply the pivot by the order of its projection. The modified
columns then generate the kernel of this coordinate projection.
Adding the logarithms of the projected orders gives the image order.
The two profile sums equal the tracked total involution counts
38,264,832 and 36,691,968, respectively.

Apply the existing profile bound to both partitions and use the
smaller of it and the previous bound. With the two conjugacy
refinements, this gives seed logarithms $524.662755$, $601.365320$,
and $820.008021$ at ranks ten, eleven, and thirteen, respectively.
The generator reproduces the profile table byte for byte. Run from
this directory.

~~~sh
(
    set -e
    profile_dir=$(mktemp -d)
    trap 'rm -r "$profile_dir"' EXIT
    c++ -std=c++20 -O3 order_eight_frattini_profiles.cpp -o "$profile_dir/profiles"
    "$profile_dir/profiles" > "$profile_dir/profiles.txt"
    cmp "$profile_dir/profiles.txt" order_eight_frattini_profiles.txt
)
~~~

## One central lift

For a nonabelian rank-thirteen 2-group of order $2^{24}$, quotient
by a subgroup of order two in its last nontrivial lower central
layer. The rank stays thirteen. Use the minimum of the three
available cohomology exponents for each quotient profile. Their
maximum is 163 at $(k,c,f)=(10,3,4)$, where $k=\log_2|P'|$,
$c$ is the class, and $f$ is the rank of $P'/\gamma_3(P)$.
Every other quotient has exponent at most 158.

In the exceptional case the Frattini subgroup equals $P'$.
It is abelian of exponent at most four, since its two lower
central layers are elementary abelian. Count the non-elementary
Frattini groups by the exponent-four profile bounds with the
preceding correction for $C_4\times C_2^8$. If the Frattini
subgroup is elementary, every action difference is a linear map
from its four-dimensional quotient by $\gamma_3(P)$ to the
six-dimensional $\gamma_3(P)$. For maximal action difference
rank $r\ge 2$, bound the number of images by the subgroup
basis count in the space of such rectangular maps of rank at
most $r$. For $r=1$, the same conjugacy bound of 18 for rank-one
actions on $C_2^{10}$ applies. The resulting exceptional quotient
count has logarithm $820.003167$.

Add the abelian rank-thirteen groups at order $2^{24}$ and apply
the normal-Sylow weight $2^{13}+|\operatorname{GL}(13,2)|_3$.

~~~sh
python3 -B normal_rank_thirteen_m26.py
~~~
