# The normal Sylow comparison for exponents 29 through 32

At order $3\cdot2^{m-2}$ the normal Sylow cases contribute less than $g(2^m)/4+H_m/4$ for each $29\le m\le32$. The first summand is a single allowance over all relative source types. The second is an absolute count of the complementary sources. [Proof](transition_29_32.md) · [Recurrence](transition_normal.py) · [Rank outputs](transition_counts.log)

## Weights from distinct marked quotients

Put $N=m-2$. For a source group $P$ of order $2^N$, write $M(P)$ for its number of normal-Sylow extensions, $A$ for its automorphism image on $V=P/\Phi(P)$, $z(P)$ for the rank of the central involutions in $\Phi(P)$ and $D=\binom{d+1}{2}$ for $d=\dim V$. Let $p$ count the cyclic factors of $P^{\rm ab}$ with order greater than two, $v=d(P'/\gamma_3P)$ and $w=N-d$. The proof's $u=\min(w,p+v)$ bounds the dimension lost by inflation on $H^2(V,\mathbb F_2)$. Each invariant functional on $\Phi(P)$ restricts to $P'$ through the elementary reduction of $P'/\gamma_3P$. The kernel of restriction factors through $\Phi(P)/P'=2P^{\rm ab}$, of rank $p$.

Write $G(t,b)$ for the binary Gaussian coefficient. A plane in the inflation image gives a pair $(E,B)$ with $|E|=2^m$, $B=C_2^2\le Z(E)\cap\Phi(E)$ and $E/B\cong P$. Changing the basis of $B$ preserves the plane. An isomorphism of pairs takes planes into the same $A$-orbit by naturality of inflation. Thus at least $G(D-u,2)/|A|$ distinct pair types occur when $D-u\ge2$. The executable gives zero relative credit when the Gaussian coefficient vanishes.

For fixed $E$, let $L=G(z(E),2)$, the number of central elementary rank-two subgroups of its Frattini subgroup. For every resulting pair, $z(E)\le z(P)+2$ by mapping these involutions to $P$. Charge that pair the weight $1/G(z(P)+2,2)$, at most $1/L$. There are at most $L$ pair types above $E$. Each pair determines one quotient isomorphism type and hence one source profile. Consequently all source groups together charge at most one above $E$. The relative inequality guarantees charge at least $4M(P)$ from the pairs built for each accepted $P$. Summing gives the one-quarter allowance.

The bound on $M(P)|A|$ holds with the ordinary lower central profile. The $v$-space of alternating forms from $P'/\gamma_3P$ reduced modulo two is invariant under $A$, as is the joint support of these forms. The image of $P^{\rm ab}[2]$ in $V$ gives the other invariant subspace, of codimension $p$. The parabolic groups in the proof have three covector orbits when the preserved space is proper and nonzero. Conjugacy classes of elements of order dividing three inject into the classes in the Levi quotient by conjugacy of coprime complements. Stabilizing the joint support and then one chosen maximum-rank alternating form gives the third bound, since its orbit in the pencil has at most $2^v-1$ elements. The maximum in the code includes all possible ranks and support dimensions. The restriction on the supports in the rank-two case follows by intersecting support planes of decomposable forms.

## Metadata of the central quotient

A nonabelian group $P$ of class $c$ has $1\le z(P)\le w-c+2$. Its last lower central term contains a central involution in $P'$. Factoring out the entire elementary subgroup counted by $z(P)$ gives a quotient of class at least $c-1$, whose derived subgroup therefore has logarithmic order at least $c-2$. Its Frattini subgroup has order $2^{w-z(P)}$.

Fix the abelianization and $k=\log_2|P'|,c,v$. The test is monotone in $z(P)$. Let $z_0$ be the first integer in this range where it fails. Every remaining source has an elementary central subgroup $B\le P'$ of rank $b=\max(0,z_0-p)$, since the image of its central Frattini involutions in $2P^{\rm ab}$ has rank at most $p$. A source with $b>k$ cannot occur. For $b=0$, the executable uses the ordinary count of all sources in that profile.

For $b>0$ put $Q=P/B$. Its abelianization has exactly the original cyclic exponents. Its derived order exponent is $k-b$. Centrality makes its class $c$ or $c-1$. Its second lower central layer is $P'/(\gamma_3(P)B)$, a quotient of the old layer by an elementary subgroup of rank at most $b$. Hence $v-b\le v(Q)\le v$. The quotient sum uses precisely this condition and includes $c(Q)=1,v(Q)=0$ when relevant. The subgroup $B$ may meet the first commutator layer, so allowing the decrease in $v$ is necessary.

Since $B\le\Phi(P)$, the transgression of $B^*$ into $H^2(Q,\mathbb F_2)$ is injective. For each $Q$, changing bases of $B$ leaves at most $G(E,b)$ possible extensions if $E$ bounds its second cohomology dimension. Each remaining source occurs over at least one such quotient. Counting a source multiple times only enlarges the absolute upper bound. Taking its minimum with the ordinary profile bound is valid. The elementary count of all groups of rank $d$ also bounds the sum of the genuinely remaining nonabelian sources and all abelian sources of rank $d$, so the minimum at the end of the rank loop is valid. Multiplying by the elementary normal-Sylow action weight gives the absolute bound. Comparing this count with $H_m$ requires no selection of target groups and consumes no second copy of the relative allowance.

## Numerical comparison

The computation uses the individual rank bit lengths $b_d$ from the completed normal calculation and the conservative upper bound $U_m=\sum_{d=1}^{m-2}(2^{b_d}-1)$. Each rank occurs exactly once. Compute $H_m=\prod_{i=0}^{m-d_0-1}(2^{\binom{d_0+1}{2}}-2^i)/(|\mathrm{GL}(d_0,2)||\mathrm{GL}(m-d_0,2)|)$ for $d_0=\lfloor(2m-1)/3\rfloor$. Integer division gives the following values. Every row satisfies $4U_m<H_m$.

| $m$ | $d_0$ | $\lfloor\log_2 H_m\rfloor$ | $\lceil\log_2 U_m\rceil$ | $\lfloor\log_2(H_m/U_m)\rfloor$ |
| ---: | ---: | ---: | ---: | ---: |
| 29 | 19 | 1442 | 1425 | 18 |
| 30 | 19 | 1611 | 1587 | 25 |
| 31 | 20 | 1792 | 1781 | 12 |
| 32 | 21 | 1982 | 1977 | 6 |

The ordinary recurrence uses the general tensor bound on every quotient. In class two its quadratic orbit bound acts on the order-two direct factors of the abelianization. This is the representation given by the degree-two Künneth decomposition, including for mixed cyclic types. The orbit estimate and its characteristic-two eigenspace bound follow from the same orbit and cohomology bounds. [Orbit and cohomology bounds](normal_sylow_23_28.md)
