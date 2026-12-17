# Counting entire lower central layers in the neither-normal Sylow case

For $21\le n\le27$ , put $m=n+3$ . The number of groups of order $6\cdot2^n$
with neither Sylow subgroup normal is below $2^{-37}g(2^m)$ . At $m=24$ the
exact upper bound is below $2^{725}$ . The [integer computation](s3_whole_layers.py)
applies the earlier [rank-three pencil recurrence](s3_rank_three.md) with the
following changes.

| $m$ | Base-two logarithm of upper bound | Base-two logarithm of Higman lower bound |
| --- | --- | --- |
| 24 | 724.824126 | 777.580971 |
| 25 | 837.468855 | 890.580993 |
| 26 | 959.438272 | 1010.581004 |
| 27 | 1092.785863 | 1144.582414 |
| 28 | 1238.913599 | 1289.582419 |
| 29 | 1399.955813 | 1442.582422 |
| 30 | 1574.445709 | 1611.583126 |

## The cases with elementary lower central layers

For the kernel $P=O_2(G)$ , let $2^n=|P|$ , $d=d(P)$ , $k=\log_2|P'|$ ,
$c=\operatorname{cl}(P)$ , and $v=d(P'/\gamma_3(P))$ . Write $s=n-d-k$ and
$L_i=\gamma_i(P)/\gamma_{i+1}(P)$ . If $s=0$ or $1$ , then every $L_i$ for
$i\ge2$ is elementary abelian. Indeed $P/P'$ is elementary abelian or has one
cyclic factor of order four and all other factors of order two. Simple iterated
brackets are multilinear on the abelianization and the brackets of lifts of its
cyclic generators span each graded layer. A bracket whose entries all lie in the
order-four cyclic factor is zero. Every other bracket involves a generator of
order two, so it is killed by two.

The rank-one and rank-two [multiplier bounds](s3_kernel_262144.md) , including
the [rank-one radical argument](radical_tensor_32768.md) , therefore extend to
$s=1$ in the cases $c\ge3$ and $v=1,2$ . In both cases apply the commutator
argument to $W=(P/Z(P))^{ab}/2(P/Z(P))^{ab}$ . The commutator values factor
through the reduction modulo two, as do the tensor products in the Ellis–Wiegold
inequality, since the $L_i$ are elementary abelian. The multiplier of $P/P'$ has
order $2^{\binom d2}$ , the same as when $s=0$ . The rank-three bound extends
for the same reasons. Its proof uses the graded Jacobi identity and the
three-dimensional space of commutator forms. The additional rank-two savings in
the earlier rank-three computation use square identities in $P'$ and are applied only
when $s=0$ . The exponent used at $s=1$ for $v=2$ is $\binom{d+1}{2}+4k-5$ .

## Removing a full lower central layer

Assume $s\le1$ and $c\ge2$ . Set $L=\gamma_c(P)\cong C_2^t$ . It is
characteristic in $P$ and hence normal in $G$ . It is central in $P$ and lies in
$P'\subseteq\Phi(P)$ . The quotient $\bar G=G/L$ has kernel $Q=P/L$ of rank $d$
, class exactly $c-1$ , and derived exponent $k-t$ . When $c\ge3$ , its first
derived rank is still $v$ . When $c=2$ , the kernel quotient is abelian. The
$S_3$ action on the Frattini quotient is preserved, so $\bar G$ belongs to the
same neither-normal Sylow case.

For a fixed $\bar G$ , the action of $\bar G$ on $L$ factors through $S_3$ . Its
module types are indexed by the number $b$ of two-dimensional moving summands
for $C_3$ and the rank $j_L$ of the transposition minus the identity on the
fixed part, of dimension $f_L=t-2b$ . On the moving part the transposition is a
semilinear involution over $\mathbb F_4$ and has a fixed basis, giving one type
for each $b$ . On the fixed part the transposition has $j_L$ Jordan blocks of
size two and $p=f_L-2j_L$ of size one. This gives one type for each $j_L$ .

Let $E_1$ and $E_2$ be the existing upper bounds for $\dim H^2(\bar G,-)$ with
the trivial and the two-dimensional simple module, respectively, evaluated at
the fixed quotient profile. Given a short exact sequence of modules, the long
exact cohomology sequence bounds the dimension of the middle module's second
cohomology by the sum for its two end modules. A composition series of $L$ thus
gives

$$|H^2(\bar G,L)|\le 2^{f_LE_1+bE_2}.$$

Every extension counted here restricts to a central extension of $Q$ with
$L\le\Phi(P)$ . Its transgression
$\operatorname{Hom}(L,\mathbb F_2)\to H^2(Q,\mathbb F_2)$ is injective. This
follows from the five-term sequence because every homomorphism from $P$ to $C_2$
vanishes on $L$ . If a module automorphism fixes the restricted cohomology
class, it fixes this map after the induced change of its argument. Injectivity
implies the automorphism is the identity. Hence the module automorphism group
acts freely on the admissible cohomology classes. Each orbit gives one extension
up to an automorphism of the identified kernel. The integer computation divides the
cohomology bound by the group order and takes the floor.

For the $b$ moving copies the module automorphism group has order
$|\operatorname{GL}(b,2)|$ , since the matrices commuting with the semilinear
involution are defined over $\mathbb F_2$ . For the fixed module, order a basis
by the transposition image, representatives for the trivial blocks, and
complements to the transposition kernel. A commuting invertible matrix has
diagonal blocks of sizes $j_L,p,j_L$ , with the first and third equal, and three
arbitrary upper off-diagonal blocks. Its order is therefore

$$|\operatorname{GL}(j_L,2)|\,|\operatorname{GL}(p,2)|\,2^{j_L^2+2j_Lp}.$$

The two orders multiply. Summing the divided bounds over $b,j_L$ and over the
possible widths $t$ gives a valid estimate at the original profile. The computation
takes its minimum with the previous chief-factor estimate.

## Direct count for the class-two terminal profiles

When $c=2$ and $s=0$ , the Frattini subgroup equals the elementary abelian
derived subgroup and is central. Put $f=d-2a$ , where $a$ is the moving
multiplicity of the order-three element on the Frattini quotient. Put
$j=\operatorname{rank}(\bar\beta-1)$ on its fixed block. Choose a basis of the
Frattini quotient with canonical induced actions of the order-three element and
the transposition. The corresponding marked class-two kernels have an invariant
quotient of the universal square and commutator module. Its fixed dimension is
$u_0=f(f+1)/2+a^2$ and its moving multiplicity is $u_1=fa+a(a+1)/2$ . The number
of possible relation kernels is at most

$$\sum_b {u_0\brack k-2b}_2{u_1\brack b}_4.$$

After fixing the order-three lift up to conjugacy by the kernel of reduction in
the automorphism group, the transposition lift is determined by the images of
$f+a$ module generators, at most $2^{(f+a)k}$ choices. Its square is fixed by
both actions, at most $2^{f-j+k}$ choices. This is the existing
[marked class-two count](cofactor_three_class_two.md#neither-sylow-subgroup-is-normal)
, applied to individual profiles inside the recurrence.
