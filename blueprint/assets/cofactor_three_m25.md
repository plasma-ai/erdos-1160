# Odd part three in the exponent-25 comparison

The only order with odd part three in $(2^{24},2^{25}]$ is
$3\cdot2^{23}$. Its number of groups is below one eighth of the Higman
lower bound with parameters $(16,9)$. The integer comparison is in
[`cofactor_three_m25.py`](cofactor_three_m25.py).

For groups with a normal Sylow subgroup, a rank-$d$ Sylow 2-subgroup
$P$ has weight at most $2^d+|\operatorname{GL}(d,2)|_3$. This is the
same estimate used for order $3\cdot2^{22}$. The rank-one kernel is cyclic.
At ranks two through eight, quotient by a central involution in
$\Phi(P)$. This preserves rank and allows the rank bounds at order
$2^{22}$ and the maximum central lift cost at each rank. The established
refined abelian seed bound at rank nine specializes to order $2^{23}$.
See [the rank-eleven and high-rank bounds](normal_rank_eleven_m25.md)
for ranks eleven through twenty-three. At rank twelve the combined
computation applies its lift maximum to all rank-twelve groups of order
$2^{22}$. An abelian group of order $2^{23}$ and rank twelve has a
central involution in its nontrivial Frattini subgroup, so its
quotient retains rank twelve. The maximum includes this abelian
quotient profile. The following rank-ten calculation
uses [`normal_rank_ten_m25.py`](normal_rank_ten_m25.py).

When neither Sylow subgroup is normal, the action on the three Sylow
2-subgroups gives an $S_3$ quotient. The established whole-layer count
for a kernel of order $2^{22}$ gives an upper exponent of $837.468855$.

## Rank-ten central quotients

For a rank-ten 2-group, the profile $(n,k,c,f)$ records the logarithm
of the order, the logarithm of the derived order, the nilpotency class,
and the rank of $P'/\gamma_3(P)$. Write $d=10$, $s=n-d-k$ and
$D=\binom{d+1}{2}$. The integer $s$ measures the excess logarithmic
order of the abelianization over its rank. If $P$ is nonabelian, choose
a central involution in its last nontrivial lower central layer. Its
quotient decreases $n,k$ by one and retains $d$ and $s$. The class can
decrease by at most one. The rank $f$ is unchanged when $c\ge3$ and
can decrease by at most one when $c=2$. The bounds on the dimension
of $H^2(P,\mathbb F_2)$ are the pointwise minimum of the estimates
in [`rank_ten_4194304.py`](rank_ten_4194304.py) and [`s3_whole_layers.py`](s3_whole_layers.py).

Apply this quotient step down to order $2^{20}$ or until an abelian
group is reached or a class-three profile with $s\le1$ occurs. Count
each terminal profile directly and follow central lifts to order
$2^{23}$, subject to the same stopping rule. At each step the number
of possible immediate lifts is at most $2^{\dim H^2}$, so the product
along a maximum-exponent continuation bounds all continuations. For
order $2^{20}$, the established rank-ten Frattini-1024 count bounds
the ordinary seed profiles, with a maximum lift cost of 345. The
profile $(20,8,4,1)$ is counted separately. At $(20,10,3,4)$ use the
established exceptional seed bound from [`rank_ten_4194304.py`](rank_ten_4194304.py).

## Class four, first rank one, abelianization excess two

For the seed $(20,8,4,1)$, write $A=P/P'$ and
$L_i=\gamma_i(P)/\gamma_{i+1}(P)$. There are two possibilities for $A$.
It has one factor $C_8$ and the rest $C_2$, or two factors $C_4$ and
the rest $C_2$. The alternating bracket on $A$ generates the cyclic
$L_2$. The order of each bracket of two cyclic generators divides the
smaller of their orders. In particular $|L_2|=2^b$ with $b\in\{1,2\}$.

Choose two generators $x,y$ with $t=[x,y]$ generating $L_2$. Such a
pair exists because otherwise every generator of $L_2$ from brackets
would lie in $2L_2$. For each $z\in A$, Jacobi writes $[t,z]$ as a
linear combination of $[t,x]$ and $[t,y]$, since $[y,z]$ and $[z,x]$
are multiples of $t$. These two elements have order at most $2^b$.
Hence $u=\log_2|L_3|$ is at most $2b$. The class is four, so both
$u$ and $v=\log_2|L_4|=8-b-u$ are positive.

For each of the two abelianization types, the count of central
extension classes of $A$ by $C_{2^b}$ is bounded by $2^{D+3}$.
The universal coefficient sequence gives the exponent as the sum of
$\min(b,e_i)$ and $\min(b,e_i,e_j)$ over individual cyclic factors
and pairs, where $2^{e_i}$ are the orders of the factors of $A$.
The excess over $D$ is at most two in the individual terms and
at most one in the pair terms. Each of $L_3$ and $L_4$ is central
in the corresponding extension. There are at most $2^w$ abelian
types of order $2^w$, by counting partitions of $w$ through its
ordered compositions. For a fixed type of order $2^w$ the central
cohomology classes over a group $Q$ number at most
$2^{w\dim H^2(Q,\mathbb F_2)}$, by induction on a filtration of the
coefficient group with trivial order-two factors. The script applies
these bounds first to $L_3$ over $P/\gamma_3(P)$ and then to $L_4$
over $P/\gamma_4(P)$, using their known quotient profiles.

## Jacobi restriction on class-three seeds

If $s\le1$, the abelianization type is fixed by $s$, and each $L_i$
for $i\ge2$ is elementary abelian. The simple commutators of cyclic
generators span each layer. Every nonzero one uses at least one of
the generators of order two. This follows because $A$ has at most one
cyclic factor of order greater than two.

The transgression for the extension defining $P/\gamma_3(P)$ gives an
$f$-space in $H^2(A,\mathbb F_2)$ of dimension $D$. The map to the
space of alternating commutator forms on $V=A/2A$ is surjective with
kernel of dimension $d$. The transgressed $f$-space projects injectively
because the commutators generate the first layer. Thus a basis of the
dual of the first layer gives linearly independent commutator forms.

Fix a nonzero linear functional on $L_3$. Since brackets $[L_2,V]$
generate $L_3$, the induced pairing on $L_2\times V$ is nonzero.
If its rank is $r$, choose a basis $x_1,\ldots,x_r$ of the image
of $L_2$ in $V^*$. It defines independent forms $b_1,\ldots,b_r$
in the commutator space by duality. Jacobi gives the relation
$\sum_i x_i\wedge b_i=0$. For $r=1$, the nonzero form $b_1$ is
decomposable, so the number of possibilities is ${d\brack 2}_2$.
Over $\mathbb F_2$ each 2-plane supports precisely one such form.

For $r\ge2$, choose the $r$-space $X$ spanned by the $x_i$, in
${d\brack r}_2$ ways, and fix its basis. Choose a complement to $X$.
The components of the exterior relation with one factor from $X$
force the complement-only component of each $b_i$ to vanish. Write
$b_i=\beta_i+\sum_j x_j\wedge p_{ij}$ with $\beta_i\in\Lambda^2 X$
and $p_{ij}$ in the complement. The components with two factors from
$X$ give $p_{ij}=p_{ji}$. There are at most
$2^{(d-r)\binom{r+1}{2}+r\binom r2}$ tuples. The remaining Jacobi
equations only further restrict the count.

For each tuple of independent forms there are at most $2^{rd}$
choices of lifts to $H^2(A,\mathbb F_2)$, and a choice of lifts is
in at most ${D-r\brack f-r}_2$ $f$-spaces. Summing over $r$, with
the separate count at $r=1$, bounds the number of first extensions.
For each, the transgression from the elementary third layer gives
a $(k-f)$-space in $H^2(P/\gamma_3(P),\mathbb F_2)$. Its Gaussian
count gives the remaining factor. Both transgressions are injective
by the five-term sequence since the respective kernels are in the
derived subgroups. Changing the kernel basis preserves the subspace,
so a subspace describes at most one class of extensions for a fixed
quotient and elementary kernel.

Run the combined computation from the directory containing this file.

~~~sh
python3 -B cofactor_three_m25.py
~~~
