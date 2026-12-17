# The pointwise comparisons at exponents 29 through 32

Write $g(N)$ for the number of isomorphism classes at order $N$ and $H_m$ for the Higman lower bound at rank $\lfloor(2m-1)/3\rfloor$. Direct integer division in the Higman formula gives

| $m$ | Rank | $\lfloor\log_2 H_m\rfloor$ |
| ---: | ---: | ---: |
| 29 | 19 | 1442 |
| 30 | 19 | 1611 |
| 31 | 20 | 1792 |
| 32 | 21 | 1982 |

For a fixed odd part $h>1$, put $a=m-\lceil\log_2 h\rceil$. Whenever $a\ge0$, $2^a h$ is the largest order with that odd part below $2^m$. Multiplication by a direct factor $C_2$ is injective on group types by the Krull-Remak-Schmidt theorem. Thus bounding $g(2^a h)$ suffices for all orders with this odd part. At pure powers of two the same map gives strictness, since the cyclic group of order $2^m$ is outside its image. For $m\ge21$ the odd-order counting estimate bounds the sum over odd orders below $2^m$ strictly by $g(2^m)$, using Feit and Thompson for solvability. [Higman construction](assets/order_4096.md) · [Odd-order counting estimate](assets/odd_order_comparison.md)

## Odd part three

At order $3\cdot2^{m-2}$, a group with neither Sylow subgroup normal has three Sylow 2-subgroups. The action on their cosets gives the full symmetric group $S_3$. Its kernel $P=O_2(G)$ has order $2^n$, where $n=m-3$. A lift of the three-cycle of order three acts nontrivially on $V=P/\Phi(P)$. Otherwise its action on $P$ would be trivial by the binary Frattini kernel theorem, and the preimage of the subgroup of order three would have a characteristic Sylow 3-subgroup. That would give a normal Sylow 3-subgroup of $G$.

### A multiplier estimate for three or fewer commutator forms

Use $Q$ for a binary group appearing in a quotient of $P$. Write $d=d(Q)$, $D=\binom{d+1}2$, $2^k=|Q'|$, $s=\log_2|Q/Q'|-d$, $c=\operatorname{cl}(Q)$ and $L_i=\gamma_i(Q)/\gamma_{i+1}(Q)$. Put $v=d(L_2)$ and $r=\sum_{i=2}^c d(L_i)$. For $c\ge3$,

$$
\dim H^2(Q,\mathbb F_2)\le D+\binom{s}{2}+(s-1)(k-r)+C_v(r).
$$

Here $C_1(r)=r$ and $C_2(r)=4r-5$. For $v=3$ use the largest of

$$
 r(h-1)-\max(1,3h-9)-\sum_{i=3}^c\max(0,h-i),
 \qquad 3\le h\le\min(9,d),
$$

and $4r-6$ if $d\ge10$. In the recurrence $r$ ranges from $\max(v+c-2,\lceil k/(1+\lfloor s/2\rfloor)\rceil)$ through $k$. To see the exponent restriction, split $Q/Q'$ into $d$ cyclic factors. The smaller order of any two distinct factors is at most $2^{1+\lfloor s/2\rfloor}$. Their commutators generate $L_2$, and their iterated brackets generate all higher layers.

For the proof put $W=(Q/Z(Q))^{\rm ab}/2(Q/Z(Q))^{\rm ab}$ and $\delta=\dim W$. Apply the Ellis-Wiegold inequality and then reduce the bracket maps $\Psi_i$ modulo two. The multiplier of the abelianization has logarithmic order at most $\binom d2+\binom s2$, by its exterior square. The logarithmic size of $\prod_{i\ge2}(L_i\otimes (Q/Z(Q))^{\rm ab})$ is at most $r\delta+s(k-r)$. At each height above one, there are at most $s$ cyclic factors of $(Q/Z(Q))^{\rm ab}$ with that height, and the corresponding heights of the $L_i$ sum to $k-r$. The factor $|Q'|$ in the multiplier inequality subtracts $k$. Universal coefficients add $d$. The result is the displayed estimate with $C_v(r)$ replaced by $r(\delta-1)-\sum\dim\operatorname{im}\overline\Psi_i$. [Rai, Proposition 2.1](https://arxiv.org/html/2301.09101#S2) · [Kalithasan, Mavely and Thomas, Sections 2 and 3](https://arxiv.org/html/2309.02793v6)

Let $b_1,\ldots,b_v$ be the independent alternating forms on $W$ obtained from the bracket into $L_2/2L_2$. Their joint support is the sum of their contraction spaces in $W^*$. Write $h$ for its dimension. Its annihilator in $W$ is central in the graded Lie algebra, by Jacobi. Thus $\overline\Psi_i$ includes $(L_i/2L_i)\otimes\operatorname{ann}(\mathrm{support})$ in its image for every $i$. In the projected space of dimension $h$, a nonzero weight-$i$ simple commutator uses at most $i$ basis vectors. Placing each unused vector last in $\overline\Psi_i$ gives at least $\max(0,h-i)$ independent images. The dual of $\overline\Psi_2$ sends a tuple to $\sum x_i\wedge b_i$. In dimension $h$ the graph estimate selecting $v$ independent edge coordinates gives ranks at least $h-2,2h-5,3h-9$ for $v=1,2,3$, respectively. The last rank is also at least one for $h\ge3$. Each selected edge meets $h-2$ triples, with at most one common triple per pair of edges. The independence of the selected triples is the content of the cited graph estimate.

A nonzero third layer gives a nonzero dual Jacobi relation, since the transpose of $L_2/2L_2\otimes W\to L_3/2L_3$ takes values in its kernel. A rank-one relation $x\wedge b=0$ gives a decomposable form of support two. A rank-two relation $x\wedge b_1+y\wedge b_2=0$ with $x,y$ independent puts both forms in the space on $x,y,p,q,t$ by comparing coefficients outside $\langle x,y\rangle$. In detail, modulo $x\wedge y$, the two forms are $x\wedge p+y\wedge q$ and $x\wedge q+y\wedge t$. More generally, in a tensor-rank-$j$ relation $\sum_{i=1}^j x_i\wedge b_i=0$, each $b_i$ has the form $\sum_l x_l\wedge p_{il}$ modulo the second exterior power of the span of the $x_i$. The classes of $p_{il}$ outside that span are symmetric in $i,l$. The joint support therefore has dimension at most $j+j(j+1)/2$. For $j=3$ it has dimension at most nine.

For $v=1$ this gives $h=2$ and $C_1(r)\le r$. For $v=2$, if $h\le5$, the projected graph bound gives $r(h-1)-(2h-5)\le4r-5$. If $h\ge6$, every relation has tensor rank one. Exactly one active pencil form can then occur, since two such forms would span the pencil with joint support at most four. Write $S$ for its two-dimensional support. Brackets of $\operatorname{ann}(S)$ with degree one land in the inactive subspace of $L_2/2L_2$. This subspace commutes with degree one, by the description of the dual Jacobi kernel. Also $[L_2/2L_2,\operatorname{ann}(S)]=0$. By Jacobi every bracket of length at least three containing one of these vectors vanishes. Thus for $i\ge3$ the image of $\overline\Psi_i$ includes $(L_i/2L_i)\otimes\operatorname{ann}(S)$. The rank of $\overline\Psi_2$ is at least $2\delta-2$ since its dual kernel has dimension at most two. These estimates give $C_2(r)\le r-2$ in this case.

For $v=3$ and $h\le9$, the projected bounds give the displayed finite maximum. If $h\ge10$, a relation of tensor rank three is impossible. Two distinct planes of active forms from rank-two relations would span the whole pencil with support at most $5+5-2=8$, since their common nonzero form has support dimension at least two. A rank-one relation outside a single active plane would give support at most seven. If all relations have rank one, three independent active forms would have support at most six. Hence their active forms span a subspace of dimension at most two and joint support $S$ of dimension at most five. All the covectors in their relations also belong to $S$, by projection off $S$ and independence of the active forms. The argument in the preceding paragraph gives at least $(r-3)(\delta-5)$ independent images across the higher layers. The graph bound gives at least $3\delta-9$ at the second layer. Subtracting both quantities from $r(\delta-1)$ gives $4r-6$. This treats support dimensions eight and nine without classifying the rank-three relations there.

### Counting the $S_3$ extensions

Fix $V=P/\Phi(P)$. Write $a$ for the multiplicity of the nontrivial binary $C_3$-module, $f=d-2a$, and $j$ for the rank of a transposition minus the identity on the $f$-dimensional fixed space. These determine the module. On the moving part the transposition gives descent of scalars from $\mathbb F_4$. Given a three-cycle lift $x$ of order three, Schur-Zassenhaus conjugacy gives a transposition lift $y$ satisfying $yxy^{-1}=x^{-1}$. The two actions on $P$ and $y^2$ determine the group by collecting words into $p x^i y^j$. The fixed-kernel enumeration chooses the three-cycle action in a fixed Sylow 3-subgroup of $\operatorname{Aut}(P)$, which injects on $V$. It counts the linear transposition, lifts its action on $f+a$ module generators, and chooses its square in the common fixed space. [Fixed-kernel proof](finite_s3_extensions.md)

In a central extension of a quotient $Q$ of $P$ by an elementary abelian $K\subseteq P'$, $K$ is an $S_3$-module. For its $(F,b,e)$ fixed dimension, moving multiplicity and fixed-block reflection rank, put $t=F-2e$. If the $C_3$-fixed and moving multiplicities on $H^2(Q,\mathbb F_2)$ are $H_0,H_1$ and the fixed-block reflection rank is $R$, the three degree-two terms of the Hochschild-Serre spectral sequence have total dimension at most

$$
 (F-e)H_0 + bH_1 - tR + t(f-2j+1).
$$

The first three terms count $S_3$-maps from $K^*$ into $H^2(Q,\mathbb F_2)$. A trivial summand contributes $H_0-R$, a fixed-block Jordan pair contributes $H_0$, and a moving copy contributes $H_1$ by descent. In each remaining spectral-sequence term take $C_3$ invariants first. The tensor product of two moving simples has a fixed part with a free $C_2$ action as a module, and tensors involving a fixed-block Jordan pair are projective. The trivial summands contribute the displayed $t(f-2j+1)$. Inflation from $H^2(V,\mathbb F_2)$ loses at most $s+v$ dimensions by the five-term sequence, since invariant maps on $\Phi(Q)$ have image of rank at most $v$ on $Q'$ and have an additional $s$ dimensions on $\Phi(Q)/Q'$. On $H^2(V,\mathbb F_2)$ the corresponding three parameters are $f(f+1)/2+a^2$, $fa+a(a+1)/2$, and $j(f-j)+\binom a2$. For each possible allocation of the inflation loss between fixed and moving parts, maximize the displayed linear bound at the two integer endpoints allowed by $H_0+2H_1\le\dim H^2(Q,\mathbb F_2)$. [Module calculation](assets/s3_early_bridge.md) · [Inflation loss](assets/s3_kernel_65536.md)

Every nonabelian kernel has a nonzero elementary irreducible submodule in the last lower central layer. Removing this module preserves $d,a,j$ and changes the class by at most one. The two simple binary modules have dimensions one and two. Summing the corresponding cohomology bounds over admissible quotient profiles counts all possibilities. One may alternatively remove the entire last layer, whose quotient has class one less. For elementary $K$ the group of module automorphisms acts freely on admissible cohomology classes, since the restricted class gives an injection $K^*\hookrightarrow H^2(Q,\mathbb F_2)$. For non-elementary $K$ use its cyclic-height flag in $K/2K$. The number of reductions of a fixed module type in the flag stabilizer is at most the order of that stabilizer times the number of flags, divided by the automorphism order of the reduced module. Lifting the action costs at most $2^{r(w-r)}$ for $|K|=2^w$, $r=d(K)$. Indeed the reductions of both generators have at most $|J|$ compatible joint lifts, where $J$ is the reduction kernel. The lifts of the three-cycle form a single $J$-conjugacy class, and then the transposition lifts lie in a coset of its centralizer in $J$. The stabilizer order cancels by the injective transgression modulo two. Filter $2K$ by simple modules to bound the remaining cohomology. [Full-layer enumeration](assets/s3_early_bridge.md)

For class three the recurrence uses $k\le3(1+\lfloor s/2\rfloor)$ when $v=1$ and $k\le7$ when $v=2$ and $s=0$. [First derived rank one](assets/order_49152.md) · [First derived rank two](assets/rank_six_65536.md)

The abelian seeds normalize the induced $S_3$ action on $V$ and record the cyclic-height flag. An elementary Frattini subgroup in class two also admits the direct count of invariant quotients of the universal squares-and-commutators module, followed by the same lift and square choices. The chief-factor recurrence uses $2^{nd(n-d)/2}$ for every small unrestricted seed. If $n=d+1$, the central Frattini subgroup has order two and the quadratic map to it has at most $(\lfloor d/2\rfloor+1)2^d$ types by fixing the rank of the polar form and then recording its $d$ squares. [Rank bound](assets/odd_order_comparison.md#a-bound-by-frattini-rank-for-prime-powers) · [Invariant class-two calculation](assets/s3_early_bridge.md)

The computation uses the preceding pencil bounds and the ordinary tensor bound, follows the two recurrences above, and sums over $d,a,j,k,c,v$. Its four strict upper bounds on the neither-normal count are $2^{1392},2^{1592},2^{1753},2^{1956}$. In particular this count is below $H_m/8$ in every case. [Integer computation](transition_s3.py)

### Quadratic-form orbits for the normal Sylow cases

For a binary vector space $V$ of dimension $d$, let $D=\binom{d+1}{2}$. Some class-two counts below require the number of orbits on $w$-spaces in a space of quadratic forms under $\mathrm{GL}(n,2)$, fixing a specified complement of dimension $l=d-n$. The module is a sum of the symmetric square of the natural or dual $n$-space, $l$ copies of that $n$-space, and a trivial summand of dimension $T$. When the class-two quotient has arbitrary abelianization, choose the $n$ elementary direct factors and fix the higher cyclic factors. Then $T=\binom{l+1}{2}$ by the product formula in cohomology, and $H^2(C_2^n,\mathbb F_2)$ is the symmetric square of the dual natural module.

Let $g\in\mathrm{GL}(n,2)$ have centralizer algebra dimension $C$ on the natural module. On the symmetric square every eigenspace over the algebraic closure has dimension at most $(C+n)/2$. To prove this, dualize to symmetric bilinear forms, which preserves the maximum geometric multiplicity. Decompose the natural module into individual Jordan blocks. A bilinear block from the pair $(i,j)$ is zero unless its eigenvalues have product the prescribed scalar. Otherwise its dimension is the smaller of the two block lengths. The total over all ordered pairs is at most $C$. In fact, at each Jordan height $t$, if $h_{\alpha,t}$ counts blocks of eigenvalue $\alpha$ and height at least $t$, the total dimension is $\sum_{\alpha,t} h_{\alpha,t}h_{\lambda/\alpha,t}$. Cauchy-Schwarz bounds this by $\sum_{\alpha,t}h_{\alpha,t}^2=C$. Symmetry makes the reversed off-diagonal block uniquely determined. The admissible diagonal block dimensions sum to at most $n$. This gives the claim. On the natural module every eigenspace dimension is at most $\lfloor\sqrt C\rfloor$ by the same formula at height one. The largest geometric multiplicity on the full module is therefore at most

$$K=\lfloor(C+n)/2\rfloor + l\lfloor\sqrt C\rfloor+T.$$

For any operator on a $w$-space, the dimension of its intertwining maps into this module is at most $wK$, by Jordan blocks and the shorter-length rule. Sum the number of injective intertwining maps over all invertible operators on the $w$-space and divide by $|\mathrm{GL}(w,2)|$. Every invariant subspace contributes exactly one, since each of its bases determines its operator. Hence the number fixed by $g$ is at most the smaller of $2^{wK}$ and the unrestricted Gaussian coefficient. Taking the dual module gives the same bound at complementary dimension.

Burnside's lemma sums these bounds with weights $1/|C_{\mathrm{GL}(n,2)}(g)|$, one per rational canonical type. An irreducible polynomial of degree $e$ with block lengths $a_i$ contributes $c=e\sum_{i,j}\min(a_i,a_j)$ to the centralizer algebra and $2^c\prod_j\prod_{i=1}^{m_j}(1-2^{-ei})$ to the centralizer group order, where $m_j$ counts the blocks of length $j$. This follows by taking the invertible elements of its endomorphism algebra modulo the radical, whose quotient is the product of general linear matrix algebras at the individual block lengths. The computation multiplies the generating series over the nonzero-polynomial types, groups by $C$, and checks that the weights sum to one at each dimension it uses. [Orbit calculation](transition_orbits.py)

### A relative estimate for small centers and an absolute estimate for large centers

Write $2^N$ for the Sylow 2-subgroup order and $P$ for its isomorphism type when either Sylow subgroup is normal. Put $A=\operatorname{im}(\operatorname{Aut}P\to\mathrm{GL}(P/\Phi(P)))$ and let $M(P)$ count the corresponding normal-Sylow types. Schur-Zassenhaus gives $M(P)\le 2^d+|\mathrm{GL}(d,2)|_3$, since a homomorphism $P\to C_2$ factors through the $d$-dimensional Frattini quotient and the three-cycle acting on $P$ can be put in one Sylow 3-subgroup. If $H\ge A$ is any linear group on this quotient, there is also the bound

$$
 M(P)|A|\le |H|(\nu_1(H)+\nu_3(H)),
$$

where $\nu_1(H)$ counts vector orbits on the dual and $\nu_3(H)$ counts conjugacy classes of elements of order one or three. Indeed conjugacy classes of three-cycle actions on $P$ inject into the conjugacy classes in $A$ by Schur-Zassenhaus in the preimage of each cyclic subgroup. Each $H$-orbit splits into at most $[H:A]$ orbits under $A$. [Action and relative counts](assets/relative_normal_larger_frattini.md)

Write $a_1\le\cdots\le a_d$ for the cyclic exponent sequence of $P/P'$ and $p=\#\{i:a_i>1\}$. Let $w=N-d$, $v=d(P'/\gamma_3(P))$, $z=\dim (Z(P)\cap\Phi(P))[2]$ and $u=\min(w,p+v)$. The image of the subgroup killed by two in $P/P'$ gives an invariant subspace of codimension $p$ in its reduction modulo two. The commutator also gives an invariant $v$-space of alternating forms, since brackets into $L_2/2L_2$ depend only on the Frattini images. Let $2r$ be the largest rank amongst these forms and $j$ the dimension of their joint support. Then $2r\le j\le\min(d,2rv)$ and $v\le\binom{j}{2}$. When $r=1,v\ge2$, either $j=v+1$ or $j=3,v\le3$. Indeed all support planes intersect in lines, since the sum of two with disjoint support has rank four. A family of pairwise intersecting planes either has a common line or is contained in a three-space. [Rank-two support argument](assets/relative_normal_cofactor_three.md)

For a preserved subspace of dimension $i$ or codimension $i$, its stabilizer has order $|\mathrm{GL}(d,2)|/{d\brack i}_2$. When $0<i<d$ it has three orbits on the dual. There are at most $(\lfloor i/2\rfloor+1)(\lfloor(d-i)/2\rfloor+1)$ conjugacy classes of elements of order dividing three, by projection modulo the binary unipotent radical. At the endpoints the sum of the two orbit counts is $\lfloor d/2\rfloor+3$. Apply these bounds at $i=p$ and $i=j$. A third bound uses an actual form of rank $2r$ on the $j$-dimensional support. Its stabilizer on that space has order

$$|\mathrm{GL}(j-2r,2)||\mathrm{Sp}(2r,2)|2^{2r(j-2r)}.$$

The image under $A$ of that form has at most $2^v-1$ possibilities. Multiply the displayed order by this number, by $|\mathrm{GL}(d,2)|/({d\brack j}_2|\mathrm{GL}(j,2)|)$ for the complementary coordinates, and by the elementary bound on $M(P)$. Take the minimum with the two stabilizer orbit estimates, then the maximum over feasible $r,j$. Write $B(d,v,p)$ for the resulting upper bound on $M(P)|A|$.

The kernel of inflation from $H^2(P/\Phi(P),\mathbb F_2)$ has dimension $u_0=d(\Phi(P)/[P,\Phi(P)]\Phi(P)^2)$. The images of $P'$ and of $\Phi(P)/P'$ need at most $v$ and $p$ generators, respectively, so $u_0\le u$. Every two-dimensional space in the inflation image gives a central extension with a marked subgroup $C_2^2$ inside the Frattini subgroup. At least ${D-u\brack2}_2/|A|$ distinct marked groups occur whenever $D-u\ge2$. Each group obtained from $P$ has at most ${z+2\brack2}_2$ possible marks, since its central Frattini involutions map to those of $P$ with a kernel of order at most four. Weight each marked group from $P$ by the reciprocal of this upper bound. The total weight at a single target is at most one, even when the marks yield different quotients. Consequently all $P$ satisfying

$$4 B(d,v,p){z+2\brack2}_2\le {D-u\brack2}_2$$

contribute in total at most $g(2^{N+2})/4$. [Marked extension proof](assets/frattini_extension_comparison.md)

For the remaining nonabelian groups of class $c$, $1\le z\le w-c+2$. There is a central involution in the last nonzero lower central term. Factoring out the whole elementary central Frattini subgroup drops the class by at most one and leaves derived order at least $2^{c-2}$. This proves the upper bound. For each profile start with the least $z_0$ in that range at which the displayed relative inequality fails. Then $P'$ contains an elementary central subgroup of dimension $b=\max(0,z_0-p)$ since the $2$-torsion in $\Phi(P)/P'\simeq 2(P/P')$ has rank $p$. Quotienting by such a subgroup preserves the abelianization, reduces $\log_2|P'|=k$ to $k-b$, and gives class $c$ or $c-1$. The first commutator-layer rank drops by at most $b$. Above each eligible quotient with $\dim H^2(Q,\mathbb F_2)\le E$, at most ${E\brack b}_2$ group types occur by the injective transgression. A single choice of subgroup in each source suffices for this upper count, regardless of how many choices the group has. For $b=0$ use the absolute group count at the original profile. All abelian sources are counted absolutely.

For the absolute calculation, count groups by their full lower central layers. A class-two group with abelianization $A$ of exponent sequence $a$ and derived subgroup $K$ of sequence $e$ is represented by at most

$$\frac{2^{\sum_{i,t}\min(a_i,e_t)+\sum_{i<j,t}\min(a_i,a_j,e_t)}}{|\operatorname{Aut}(K)|}$$

types by universal coefficients and the exterior square of $A$. If $K$ is elementary, the preceding quadratic-form orbit estimate at $l=p$ also bounds the count. The relevant extensions correspond to subspaces of $H^2(A,\mathbb F_2)$ since $K\subseteq P'$. For a higher class, remove the full last lower central layer $K$ of logarithmic order $t$, central in $P$ and contained in $P'$. Use ${E\brack t}_2$ for an elementary layer and $2^{tE}/|\operatorname{Aut}(K)|$ otherwise, over each quotient at the preceding class. The latter cohomology bound follows by filtering $K$ by cyclic groups of order two. The full automorphism group of $K$ acts freely on the admissible extension classes. Indeed the homology five-term sequence for the restricted central extension gives a natural surjection $H_2(Q,\mathbb Z)\to K$ because $K\subseteq P'$. An automorphism preserving the class acts identically on this image. The exponent of $K$ divides $2^{a_{d-1}}$ by generation of the lower central layers by brackets. These are the only restrictions used in the normal-case recurrence. For $E$ it uses the ordinary tensor bound above at all ranks. [Central layer argument](assets/full_kernel_lifts_m30.md) · [Recurrence and integer comparisons](transition_normal.py)

| $m$ | Absolute remainder for normal Sylow cases | Neither Sylow subgroup normal | Higman lower bound |
| ---: | ---: | ---: | ---: |
| 29 | $<2^{1425}$ | $<2^{1392}$ | $>2^{1442}$ |
| 30 | $<2^{1586}$ | $<2^{1592}$ | $>2^{1611}$ |
| 31 | $<2^{1780}$ | $<2^{1753}$ | $>2^{1792}$ |
| 32 | $<2^{1976}$ | $<2^{1956}$ | $>2^{1982}$ |

The command `(python3 -B transition_s3.py && python3 -B transition_normal.py)` prints the bit lengths for the neither-normal column followed by those for the normal-case column. All four normal-case remainders are below $H_m/64$, and all four neither-normal counts are below $H_m/2^{19}$. Including the normal groups covered by marked central extensions gives

$$g(3\cdot2^{m-2})<\tfrac14g(2^m)+H_m/64+H_m/2^{19}<g(2^m)/3.$$

Cancellation covers smaller orders of the same odd part. The odd-part-three comparison follows independently of the normal-Sylow rank totals and their class-specific seeds, the finite binary-rank tables, and the cumulative calculation. [Normal-case computation](transition_normal.py) · [Neither-normal computation](transition_s3.py) · [Integer output](transition_counts.log)

## The other orders

The chief-factor calculation bounds the solvable contribution for each odd part $h\ge33$ by $H_m/2$. The nonsolvable estimate bounds the nonsolvable contribution at every order in these four intervals by $2^{-19}g(2^m)$. These two statements and cancellation give the full comparison at every $h\ge33$. The fourteen odd parts $5,7,9,11,13,15,17,19,21,23,25,27,29,31$ use the [prime](mixed_finite.md#removing-every-remaining-prime-cofactor-above-three) and [composite](other_odd_23_32.md) comparisons. The odd-part-three comparison is independent of all fourteen. [Solvable chief-factor bound](mixed_finite.md) · [Nonsolvable estimates](nonsolvable_middle.md)
