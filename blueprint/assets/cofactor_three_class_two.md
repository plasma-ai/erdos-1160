# Cumulative count for odd part three and central elementary Frattini subgroup

Let $g(n)$ count isomorphism classes of groups of order $n$. For every
integer $m\ge21$, fewer than $g(2^m)/2$ groups of order at most $2^m$
with odd part three satisfy the following condition.

- If at least one Sylow subgroup is normal, the Sylow $2$-subgroup has
  central elementary abelian Frattini subgroup.
- If neither Sylow subgroup is normal, $O_2(G)$ has central elementary
  abelian Frattini subgroup.

The second condition allows a Sylow $2$-subgroup with a larger or
noncentral Frattini subgroup. The bounds used below are the Higman
lower bound and the
[effective class-two estimate](effective_frattini_class_two.md). They
give $g(2^m)\ge 2^{J(m)}$ for $m\ge6$ and
$f_H(2^r)\le 2^{Q(r)+10r}$ for $r\ge0$, where $f_H$ counts
$2$-groups with central elementary abelian Frattini subgroup and

$$
Q(r)=\frac{2r^3}{27}-\frac{4r^2}{9},\qquad
J(m)=Q(m)+\frac{2m}9-2.
$$

The $r=0$ case of the upper bound is the trivial group. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

## At least one Sylow subgroup is normal

Write $|G|=3\cdot2^r$, so $r\le m-2$. Given a Sylow $2$-subgroup
$P$ of Frattini rank $d$, a normal Sylow $3$-subgroup gives at most
$2^d$ actions $P\to\operatorname{Aut}(C_3)=C_2$. A normal Sylow
$2$-subgroup gives at most $|\mathrm{GL}(d,2)|_3$ actions up to
conjugacy. Indeed, all cyclic subgroups of order $3$ in
$\operatorname{Aut}(P)$ are conjugate into a fixed Sylow $3$-subgroup,
and the kernel of the action on $P/\Phi(P)$ is a $2$-group. Under the
class-two hypothesis an automorphism in this kernel fixes the squares and
commutators and acts by adding a homomorphism from $P/\Phi(P)$ to
$\Phi(P)$. Both extensions split by Schur–Zassenhaus.

For a finite bound on the number of $P$ with rank $d$, put
$V=P/\Phi(P)$, $w=r-d$, and $D=d(d+1)/2$. The universal square and
commutator module $U$ has dimension $D$. Its quotient maps onto
$\Phi(P)$ record the square and commutator values of a basis of $V$.
These values determine the presentation of $P$. After a basis change
on $\Phi(P)$, the data consist of the kernel of the quotient map.
Thus the groups are classified by $\mathrm{GL}(V)$-orbits of
codimension-$w$ subspaces in $U$.

To bound those orbits from above, restrict to the shears $I+A$ for
$A\in\operatorname{Hom}(\mathbb F_2^b,\mathbb F_2^{d-b})$ and
$b=\lfloor d/2\rfloor$. The number of rank-$a$ shears in this group
of order $2^{b(d-b)}$ is

$$
{b\brack a}_2{d-b\brack a}_2|\mathrm{GL}(a,2)|.
$$

On $V$, a shear of rank $a$ has $a$ blocks of size two and $d-2a$
of size one. Its difference from the identity on $U$ has rank
$\rho=a(d-a)$ and square zero. A single size-two block contributes
one to this rank on its three-dimensional square and commutator module.
A pair of size-two blocks contributes two on their tensor cross term.
A size-two block paired with a size-one block contributes one on their
cross term. All size-one terms are fixed.

Count invariant codimension-$w$ subspaces by passing to the dual and
counting invariant dimension-$w$ subspaces. Let $N$ be the resulting
square-zero difference operator on $U^*$, of rank $\rho$. For an
invariant subspace $T$, first choose $N(T)$ of dimension $i$ in
$\operatorname{im}N$, then $T\cap\ker N$ of dimension $w-i$
containing $N(T)$. The image of $T$ in $U^*/\ker N$ is determined
by its $N$-image. After these two choices $T$ is specified by a
linear map from that $i$-dimensional image to
$\ker N/(T\cap\ker N)$. This gives

$$
\sum_{\substack{0\le i\le\rho,\ 2i\le w\\w-i\le D-\rho}}
{\rho\brack i}_2 {D-\rho-i\brack w-2i}_2
2^{i(D-\rho-w+i)}.
$$

The [exact computation](cofactor_three_class_two.py) uses Burnside's lemma,
multiplies by $2^d+|\mathrm{GL}(d,2)|_3$, and sums over all ranks and
orders for $21\le m\le29$. For each $m$ the bound is less than
$2^{\lfloor J(m)\rfloor-8}$.

For $m\ge30$, put $b=\lfloor d/2\rfloor$.
The $3$-adic valuation of $|\mathrm{GL}(d,2)|$ is
$b+v_3(b!)\le3b/2\le3d/4$. This follows from
$v_3(2^{2j}-1)=1+v_3(j)$ and $v_3(2^{2j-1}-1)=0$.
Since $3^{15}<2^{24}$, the weight
$2^d+|\mathrm{GL}(d,2)|_3$ is at most $2^{6r/5+1}$.
The bound for a single $r$ is therefore $2^{Q(r)+56r/5+1}$.
Its exponent increases for $r\ge0$. Summing gives the bound
$(m-1)2^{Q(m-2)+56(m-2)/5+1}$. Its base-two log lies below $J(m)$ by

$$
\frac{4m^2}{9}-\frac{614m}{45}+\frac{2939}{135}-\log_2(m-1).
$$

At $m=30$ this gap exceeds two because $\log_2(29)<5$.
At each next integer the quadratic increases by more than one,
and the logarithm increases by less than one.

## Neither Sylow subgroup is normal

The action on the three conjugate Sylow $2$-subgroups gives a quotient
$S_3$. Its kernel is the core of a Sylow $2$-subgroup and equals $P=O_2(G)$.
Write $|P|=2^k$ with $k=r-1\le m-3$. In the preimage of the normal
$C_3$ in the quotient choose a complement $\langle c\rangle$ of order
three. Choose a lift $s$ of a transposition. Sylow conjugacy in that
preimage lets us multiply $s$ by an element of $P$ so that
$s c s^{-1}=c^{-1}$.

Let $\alpha,\beta$ be the actions of $c,s$ on $P$, and put $y=s^2$.
These data determine $G$, using the relations for conjugation on $P$,
$c^3=1$, $s^2=y$ and $s c s^{-1}=c^{-1}$. These relations reduce every
word to one of at most $6|P|$ forms. The group of that order that
provided the data is a quotient of this presentation.

As before, take $V=P/\Phi(P)$ with dimension $d$ and $w=k-d$.
The induced order-three action on $V$ has fixed dimension $f$ and
a nontrivial part of dimension $a$ over $\mathbb F_4$, where
$d=f+2a$. We have $a\ge1$. If this action were trivial, $\alpha$
would be trivial because the automorphism kernel is a $2$-group,
and then the Sylow $3$-subgroup would be normal.

The induced action of $\beta$ on $V$ is an involution that inverts
the induced action of $\alpha$. On the fixed block, its conjugacy
class is determined by the rank $j$ of its difference from the
identity. On the nontrivial block, it is a semilinear involution
for the nontrivial automorphism of $\mathbb F_4$. Such an involution
$T$ has a basis of fixed vectors over $\mathbb F_4$. For each vector
$v$ and primitive cube root $\omega$, both $v+Tv$ and
$\omega v+\omega^2 Tv$ are fixed and their $\mathbb F_4$-span
contains $v$. Consequently the induced pair on $V$ can be put in
a fixed form for each $(d,a,j)$.

On $U$, the induced action of $\alpha$ has fixed dimension $u_0$ and
nontrivial dimension $u_1$ over $\mathbb F_4$, with

$$
u_0=\frac{f(f+1)}2+a^2,\qquad
u_1=fa+\frac{a(a+1)}2.
$$

Indeed, $U$ has an exterior-square submodule with quotient $V$,
and its order-three action is semisimple. On extending scalars to
$\mathbb F_4$ the eigenvalues on $V$ are $1,\omega,\omega^2$ with
multiplicities $f,a,a$. Pairing these eigenvalues on the exterior
square and adding the quotient gives the stated multiplicities. The
kernel defining $P$ must be invariant under $\alpha$. If its quotient
has fixed dimension $u$ and nontrivial dimension $t$ over $\mathbb F_4$,
then $u+2t=w$. The count of these kernels is

$$
{u_0\brack u}_2 {u_1\brack t}_4.
$$

For a fixed kernel and a fixed action of $\alpha$ on $V$, all order-three
lifts are conjugate by automorphisms acting trivially on $V$. They
are complements in the inverse image of the cyclic order-three group,
whose kernel is a $2$-group. For the fixed lift of $\alpha$, different
lifts of $\beta$ with the same action on $V$ and the inversion relation
differ by an automorphism acting trivially on $V$ and commuting with
$\alpha$. Since the latter has to be specified only on lifts of the
$f+a$ generators of $V$ as a module for $\langle\alpha\rangle$,
there are at most $2^{(f+a)w}$ choices. The element $y$ is fixed by
both $\alpha$ and $\beta$. Their common fixed space on $V$ has dimension
$f-j$, giving at most $2^{f-j+w}$ possibilities for $y$.

Both $u_0$ and $u_1$ are at most $D-2d+2$ for
$D=d(d+1)/2$. For $u_0$ maximize the convex quadratic in $a$ at
$1$ and $d/2$, where its values are $D-2d+2$ and $d^2/4$.
The bound for $u_1$ follows from its maximum $(d+1/2)^2/6$ for $d\ge4$,
and by substitution of $a=1$ for $d=2,3$. The Gaussian coefficient
satisfies

$$
{h\brack l}_q\le q^{l(h-l)}\prod_{i\ge1}(1-q^{-i})^{-1}.
$$

For $q=2$ the product in this upper bound is less than $4$ since
$(1-1/2)(1-1/4)(1-\sum_{i\ge3}2^{-i})=9/32>1/4$.
For $q=4$ it is less than $2$ since $\sum_{i\ge1}4^{-i}=1/3$.
Thus the kernel count multiplied by both extension factors is at most
two to the exponent

$$
w(D-2d+2)+(f+a+1)w+f-j+3
\ \le\ \frac{d^2w}{2}+2w+d+1
\ \le\ \frac{2k^3}{27}+2k+1.
$$

The last inequality uses $d+w=k$ and maximizes $d^2w$ at $d=2k/3$.
For each $k$, there are at most $(k+1)^4$ choices of $(d,a,j,t)$,
with $w,u$ determined. The total is at most
$(m-2)^5 2^{2(m-3)^3/27+2(m-3)+1}$. Its base-two log lies below
$J(m)$ by

$$
\frac{2m^2}{9}-\frac{34m}{9}+5-5\log_2(m-2).
$$

At $m=21$, this is greater than $29/12$ since $19^4<2^{17}$.
The quadratic increases by more than five at each next integer.
The logarithmic term increases by less than five.

In each Sylow case the sum is less than $2^{J(m)-2}$. Adding
the sums gives the claimed bound.
