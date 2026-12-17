# A single chief-factor bound for mixed orders below $2^{32}$

Let $S(n)$ count the solvable groups of order $n$ up to isomorphism. Let $H_m$ be the largest of the usual Higman lower bounds for the number of groups of order $2^m$. On the interval $2^{m-1}<2^a h<2^m$, with $a\ge1$ and $h>1$ odd, the following argument proves
$$
 S(2^a h)<2^{\lfloor\log_2 H_m\rfloor-1}\le H_m/2
$$
for every $19\le m\le32$ and every $h\ge33$. It also covers most smaller cofactors at the low end of this range. It uses no census of groups of any order and no upper-bound table for binary groups. The recurrence and all numerical comparisons use integers. [Program](mixed_finite.py) · [Output by exponent](mixed_finite.log)

## Extension by a chief factor

Let $H$ be any finite group, $P$ a Sylow $p$-subgroup, $|P|=p^u$, and $d=d(P)$. Let $V$ be an irreducible $\mathbb F_p H$-module of dimension $r$. The number of possible module types is at most
$$
 A(H,p,r)=\begin{cases}
 \prod_{q\mid p-1}|H|_q,&r=1,\\
 \lfloor[H:P]/r\rfloor,&r>1.
 \end{cases}
$$
Indeed $V^P\ne0$, since a finite $p$-group on a nonzero vector space in characteristic $p$ has a nonzero fixed vector. Sending the coset $P$ to such a vector gives a surjection $\mathbb F_p[H/P]\to V$. Each candidate therefore occurs in any composition series of this permutation module, whose dimension is $[H:P]$. In dimension one an action is a homomorphism $H^{\mathrm{ab}}\to\mathbb F_p^\times$. A cyclic target admits at most $|H^{\mathrm{ab}}|_q$ choices on the $q$-primary part of the source, and only $q\mid p-1$ contribute.

For a group extension of $H$ by $V$, let $E$ be the preimage of $P$. Its rank is $d+s$, where $L=V\cap\Phi(E)$ has dimension $r-s$. This follows by mapping the Frattini quotient of $E$ onto that of $P$. If $u=0$, then $E=V$ and $s=r$. Every other Sylow subgroup has the same isomorphism type as in $H$.

Fix the action and $L$. The particular $L$ that arises is $P$-invariant. In $E/L$, the subgroup $V/L$ is central because $[E,V]\subseteq V\cap\Phi(E)$. It is elementary abelian and meets $\Phi(E/L)$ trivially. Take a vector space complement to its image in the Frattini quotient and pull it back. This gives a group complement to $V/L$ in $E/L$. The image of the restricted extension class in $H^2(P,V/L)$ is therefore zero. The long exact sequence gives at most $|H^2(P,L)|$ possible restricted classes. A $P$-invariant composition series of $L$ has $r-s$ trivial factors, so another use of the long exact sequence bounds this by $p^{(r-s)R(u,d)}$, where $R(u,d)$ bounds $\dim H^2(P,\mathbb F_p)$. Restriction from $H$ to $P$ is injective on degree-two cohomology with coefficients in $V$, since corestriction after restriction multiplies by $[H:P]$. [Brown, Lectures on the Cohomology of Groups, Section 3](https://pi.math.cornell.edu/~kbrown/papers/cohomology_hangzhou.pdf)

Thus the extension multiplier, including all choices of $L$ and the action, is at most
$$
 A(H,p,r){r\brack s}_p\,p^{(r-s)R(u,d)}. \tag{1}
$$
This also applies when $H$ is nonsolvable. If the group being counted has nontrivial solvable radical, take a minimal normal subgroup inside that radical. It is elementary abelian and irreducible. The radical of its quotient is the image of the radical, because any solvable normal subgroup of the quotient has solvable preimage. Starting at the trivial group and summing (1) over possible steps bounds $S(n)$ at each Sylow rank vector. Starting instead at a specified group with trivial solvable radical bounds the groups over that terminal quotient, provided its Sylow ranks are included in the initial states.

## The scalar cohomology bound

Write $k=\log_p|P'|$, $c=\operatorname{cl}(P)$, $v=d(P'/\gamma_3P)$, $z=u-d-k$, and $\delta=d(P/Z(P))$. For nonabelian $P$ put $\binom\delta2-v=\binom b2+t$, $0\le t<b$. The bound on $\dim H^2(P,\mathbb F_p)$ used in (1) is
$$
 M+T-k+d-\binom\delta3+\binom b3+\binom t2-
 \sum_{i=3}^c\max(0,\delta-i),
$$
where
$$
 M=\min\{\lfloor(d-1)(u-k)/2\rfloor,\binom d2+\binom z2\}
$$
and $T=k\delta$ in class above two. In class two take $T=\min(k\delta,v\delta+z(k-v))$.

Ellis and Wiegold's Proposition 1 gives the multiplier inequality for the first Jacobi image. Their extension on p. 193 divides by the product of all the Jacobi-image sizes. The exterior square of the abelianization contributes at most $p^M$ by summing the binomial coefficients of its successive elementary layer ranks. The tensor factors contribute at most $p^{k\delta}$. In class two the first layer contributes $v\delta$ and the remaining tensor layers contribute at most $z(k-v)$. Kalithasan, Mavely and Thomas bound the weight-two Jacobi image by the difference of the three binomial coefficients. Rai bounds the distinct higher Jacobi images by the terms in the final sum. Universal coefficients add $d$. These proofs apply at any prime. [Ellis and Wiegold, Proposition 1 and p. 193](https://doi.org/10.1017/S0004972700036327) · [Kalithasan, Mavely and Thomas, Theorem 3.3 and Corollary 3.4](https://arxiv.org/html/2309.02793v6) · [Rai, Proposition 2.1 and proof of Theorem 1.1](https://arxiv.org/html/2301.09101) · [Tensor calculation](assets/order_24576.md)

The computation maximizes the expression over $1\le k\le u-d$, $2\le c\le k+1$, $2\le\delta\le d$ and $1\le v\le\min(k-c+2,\binom\delta2)$. In class two it uses $k\le v(1+\lfloor z/2\rfloor)$. Indeed the commutator map factors through the exterior square of the abelianization. The exponent of that exterior square divides the second largest cyclic factor order, at most $p^{1+\lfloor z/2\rfloor}$. The abelian groups contribute the separate bound $\binom{d+1}{2}$. For the trivial group take zero.

## Bounding whole exponent types

Let $F(u,d)=ud(u-d)/2$, and let $R_0(u,d)=d(2u+1-d)/2$. Then $R(u,d)\le R_0(u,d)$. In the nonabelian case, discard all Jacobi subtractions, use $T\le kd$ and $M\le (d-1)(u-k)/2$, and then use $k\le u-d$. The abelian case follows directly.

In a step from $(u,d)$ to $(u+r,d+s)$, direct expansion gives
$$
 2\Delta F-2(r-s)R_0(u,d)
 \ge (r-s)\{sr+d(r+s-1)\}.
$$
Indeed, after removing the term $d(r+s-1)(r-s)$ the exact difference is $s[(u+r)(u+r-s)-d(d+2r-s)]$, which is smallest at $u=d$. If $0<s<r$, admissibility gives $d\ge1$ and $sr+d(r+s-1)\ge4s$. The Gaussian coefficient is at most $p^{2s(r-s)}$. Row echelon forms give at most $p^{s(r-s)}$ choices after fixing the pivots. Pivot sets correspond to Young diagrams in an $s$ by $r-s$ rectangle, so there are at most $2^{s(r-s)}$ choices of pivots. For $s=0,r$ the Gaussian coefficient is one. Hence the product of the Gaussian and cohomology factors along a chain at $p$ is at most $p^{F(e_p,d_p)}$.

Write $e_p=v_p(n)$, $x_p=\log_2 p$ and put $c_2=2$, $c_p=1$ for odd $p$. At each step, bound $A$ by the product of the other prime powers already present. When $p=2$ and $r=1$ there is exactly one module, so a charge at $p=2$ requires at least two units in its current block. Spread the charge uniformly among the $r$ exponent units of the new block. A pair of units of different primes is charged only if one was already present when the other was added. Its cost is at most $\max(x_p/c_q,x_q/c_p)$.

Put $D(0)=1$ and $D(e)=\sum_{r=1}^e (r+1)D(e-r)$. This counts ordered compositions into block sizes, allowing all rank gains $0,\ldots,r$ for each block. For a specified composition at every prime the number of interleavings is at most $\Omega(n)!/\prod_p e_p!$. Expand a block of size $r$ into $r$ copies of its prime to obtain an injective encoding among words with these letter counts. Maximizing $F$ over final ranks gives the logarithmic bound on the entire numerical recurrence
$$
 \sum_p \frac{e_p\lfloor e_p^2/4\rfloor}{2}x_p+
 \sum_{p<q}e_pe_q\max(x_p/c_q,x_q/c_p)+
 \log_2\left(\frac{\Omega(n)!}{\prod_p e_p!}\prod_p D(e_p)\right). \tag{2}
$$

For fixed exponents the bound (2) is convex and coordinatewise increasing in the log primes. In increasing prime order the $i$th prime is at least the $i$th prime overall. Round each such lower logarithm down in units of $1/1024$. The order limit then encloses the allowable odd-prime logarithms in a simplex. Test its vertices by assigning all spare weight to one prime at a time and rounding that coordinate upward. Every bound that reaches the target is retested on each actual prime tuple in the dyadic interval. The integer recurrence (1) tests the few remaining orders. The code computes the Higman numerator by counting spanning tuples of squares and commutators and divides by the two general linear group orders. [Higman lower count](assets/order_12288.md)

## Exact residual orders

For each row the remaining cofactors are those for which the screen does not prove the displayed bound. The unique binary exponent at cofactor $h$ in the dyadic interval is $a=m-\lceil\log_2 h\rceil$. Write $B=\{3,5,7,9,11,13,15\}$.

| Exponent $m$ | Remaining odd cofactors |
| --- | --- |
| 19 through 24 | $B$ |
| 25 | $B\cup\{27\}$ |
| 26 | $B\cup\{21,25,27\}$ |
| 27 | $B\cup\{21,25,27,29,31\}$ |
| 28 through 32 | All odd $h$ from 3 through 31 |

The command `python3 -B mixed_finite.py` lists 147 residual orders across the fourteen intervals. No order with odd part at least 33 is residual. The claim is pointwise. Comparing a sum over orders would require a separate budget.

## Removing every remaining prime cofactor above three

For every $19\le m\le32$ and each $q\in\{5,7,11,13,17,19,23,29,31\}$, the following count gives $g(q2^a)<H_m/2$ where $a=m-\lceil\log_2 q\rceil$. All groups at these orders are solvable by Burnside's two-prime theorem. [Prime-cofactor computation](mixed_prime.py) · [Minimum margins](mixed_prime.log)

Let $U(u,d)$ be the smaller of $2^{ud(u-d)/2}$ and the power of two given by the table of ordinary group bounds at order $2^u$ and rank $d$. The recurrence fixes the abelianization, starts with central extensions of class two, and counts extensions by the last lower central layer in groups of higher class. The full linear action on elementary cyclic summands of the abelianization is available in the class-two orbit bound. The table lists 435 base-two upper exponents for $1\le u\le29$, and the prime comparison uses $10\le u\le29$. The command `python3 -B mixed_prime.py` prints the minimum margins, with the tightest prime comparison at $q=7,m=32$, where the upper count is strictly below $2^{1961}$ and $\lfloor\log_2 H_{32}\rfloor=1982$. [Minimum margins](mixed_prime.log) · [Ordinary rank recurrence](other_odd_23_32_ranks.py) · [Integer rank table](other_odd_23_32_ranks.tsv) · [Class-two orbit argument](transition_29_32.md#quadratic-form-orbits-for-the-normal-sylow-cases)

If the Sylow subgroup at $q$ is normal, each binary Sylow group of rank $d$ has at most $|q-1|_2^d$ actions on it. If the binary Sylow subgroup is normal, there are at most $|\mathrm{GL}(d,2)|_q$ actions on it up to conjugacy, by putting the image in one Sylow $q$-subgroup of its automorphism group. The Frattini kernel of the automorphism group is a $2$-group. In both cases the extension splits. [Elementary rank bound](assets/odd_order_comparison.md)

Otherwise put $P=O_2(G)$ and $\Gamma=G/P$. The Fitting subgroup of $\Gamma$ is $C_q$, because it is nontrivial, nilpotent and of odd order. It is self-centralizing, so $\Gamma=C_q\rtimes C_J$ where $J=2^j$, $1\le j\le v_2(q-1)$, and the action is faithful. For each $j$ choose the generator of $C_J$ to act by a fixed unit of order $J$ modulo $q$. The preimage of $C_q$ is $P\rtimes\langle c\rangle$ with $|c|=q$. Conjugation by $c$ on $P$ is nontrivial, since otherwise its subgroup would be characteristic in that preimage. By conjugacy of its Sylow $q$-subgroups, the chosen generator of $C_J$ lifts to $x\in N_G(\langle c\rangle)$. Its relation value $x^J$ belongs to $C_P(c)$. Conjugation by $c$ and by $x$ on $P$, together with $x^J$, specify the multiplication on the $J$ cosets of $P\rtimes\langle c\rangle$. [Prime quotient and lift argument](assets/prime_odd_parts_m25.md)

Write $u=a-j$, $d=d(P)$, and $f=\operatorname{ord}_q(2)$. On $P/\Phi(P)$ the action of $c$ has fixed dimension $z=d-ft$ and moving dimension $ft$ for some $t\ge1$. All nontrivial simple constituents have dimension $f$. In a decomposition of the moving module into simple types of multiplicities $t_i$, one has $\sum_i t_i=t$. The moving part of the linear action of $x$ intertwines the action of $c$ with its specified power. If such an intertwiner exists, the set is a coset of a group of size $\prod_i|\mathrm{GL}(t_i,2^f)|\le2^{ft^2}$. The fixed block has at most $2^{z^2}$ choices. For $J=2$ it is an involution, allowing the identity, with exact count
$$
 I(z)=\sum_{i=0}^{\lfloor z/2\rfloor}{z\brack i}_2{z-i\brack i}_2|\mathrm{GL}(i,2)|.
$$
Choose the image and containing kernel of the square-zero map $x-1$, then its isomorphism from the quotient onto its image.

The binary group algebra of $C_q$ is a product of finite fields. Hence the whole module is generated over this algebra by exactly $\max(z,\max_i t_i)\le\max(z,t)$ vectors. Indeed, generators may be chosen simultaneously in all isotypic components using the coordinate projections of the product algebra. Their lifts to $P$ and their $c$-translates generate $P$ by the Burnside basis theorem. Two lifts of the prescribed linear action of $x$ differ by a Frattini-kernel automorphism commuting with $c$. Its images on the chosen generators have at most $2^{(u-d)\max(z,t)}$ possibilities. The value $x^J$ has at most $2^{u-d+z}$ choices since its image in the Frattini quotient lies in the $c$-fixed subspace.

The computation takes the maximum over $t$, multiplies by the number $|\mathrm{GL}(d,2)|_q$ of possibilities allowed for conjugation by $c$, and sums over $d,j$ with the factor $U(a-j,d)$. Adding the two normal contributions gives the claimed bounds. The only residual cofactors from the first section are $3,9,15$ at $m=19,\ldots,24$, then additionally $27$ at $25$, and additionally $21,25,27$ at $26,\ldots,32$. Thus 64 orders remain in all.
