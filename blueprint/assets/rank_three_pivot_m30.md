# Maximal action rank three with two width-five commutator layers

Consider a class-three 2-group $P$ with elementary abelianization
of rank $d$ and derived order $2^{10}$. Suppose $E/B$ and $B$ each
have dimension five, where $E=P'$ and $B=\gamma_3(P)$. The integer
computation bounds the case where the maximum rank of an action difference
is three. It gives seed exponents $631.676319$ at $d=12$ and
$721.688861$ at $d=13$. [Program](rank_three_pivot_m30.py)

The group $E$ is abelian, and the doubling map $D:E/B\to B$ records
the pair $(E,B)$. The action differences form a subspace $U$ of
$\operatorname{Hom}(E/B,B)$, with images spanning $B$. Thus an
action image of dimension $s$ has $s\ge2$ in this branch. Choose
a rank-three difference $J$. When $s>3$, choose $J\ne D$. This is
possible because a nonzero three-by-three minor has degree at most
three as a Boolean polynomial on $U$. It is nonzero at at least
$2^{s-3}$ points, by fixing variables outside a maximal-degree
monomial. For $s\le3$, the count allows $J=D$ and norm zero.

Fix $J$ to have upper-left block $I_3$ and all other blocks zero.
Write candidate pairs as $(J,D)$ up to simultaneous changes of
bases on $E/B$ and $B$. The stabilizer of $J$ projects to the
block lower triangular source group with diagonal blocks of sizes
three and two. The kernel on the source acts on $D$ by arbitrary
invertible operations on the lower two rows and by adding their
linear combinations to the top rows. Taking the reduced basis
of the lower row space and reducing the top rows modulo that
space gives the orbit representatives of this kernel. The count
of representatives is

$$\sum_{i=0}^2 {5\brack i}_2 2^{3(5-i)}=239104.$$

The quotient acts by adding rightmost columns to other columns,
and by simultaneous top-row and first-three-column transvections.
For each pair $i\ne j$ among the first three coordinates, the latter
adds row $j$ to row $i$ and column $i$ to column $j$. These generate
the projected block lower triangular group, so the connected
components on the canonical matrices give exactly the stabilizer
orbits. Both $\operatorname{rank}D$ and the norm rank
$\operatorname{rank}(D+J)$ are preserved. The orbit counts by norm
rank zero through five are $1,5,20,45,40,13$.

The later vectors of a basis of $U$ are among the matrices $M$ for
which both $M$ and $M+J$ have rank at most three. For each choose two
three-spaces containing their images. If these intersect in dimension
$t$, their sum is a $(6-t)$-space containing the image of $J$.
For a fixed pair of spaces, each column of $M$ belongs to an affine
intersection with at most $2^t$ elements. Counting the possible sums,
three-spaces, intersections and complementary subspaces gives the
upper bound

$$
K=\sum_{t=1}^3 {2\brack 3-t}_2{6-t\brack 3}_2{3\brack t}_2
2^{(3-t)^2+5t}=1233408.
$$

For each fixed pair $(J,D)$, the number of action images of dimension
$s$ is at most $\prod_{j=1}^{s-1}(K-2^j)$ divided by
$|\operatorname{GL}(s,2)|/(2^s-1)$. Every eligible image has exactly
that many ordered bases starting with $J$. The norm of $1+J$ is
$D+J$. If its rank is $t$, the fixed subgroup has order $2^7$ and
the positive cyclic cohomology groups have order $2^{7-t}$.
Apply the cyclic splitting bound with exponent
$7\binom d2+d(7-t)$ and sum over the orbit counts and action
dimensions. [Cyclic splitting and action setup](class_three_rank_action_m26.md)
