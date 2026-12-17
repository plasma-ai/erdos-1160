# Finite chief-factor bounds

The solvable screen covers the dyadic intervals \(19\le m\le32\). The radical-free terminal calculation gives the claimed all-group comparison for the part of this screen below \(2^{29}\). It counts 241 nonabelian simple types and 2,229 possible terminal orders. For larger orders use the [nonsolvable bounds](nonsolvable_middle.md). [Solvable proof](mixed_finite.md) · [Terminal proof](chief_terminals.md)

## Counting a single extension

Fix a group \(H\), a Sylow subgroup \(P\) of order \(p^u\) and rank \(d\), and an irreducible \(\mathbb F_pH\)-module \(V\) of dimension \(r\). The simple modules of dimension \(r>1\) are each quotients of the same permutation module \(\mathbb F_p[H/P]\). Indeed \(\operatorname{Hom}_H(\mathbb F_p[H/P],V)\cong V^P\ne0\). Distinct simple quotients of the same dimension require distinct composition factors. This gives at most \(\lfloor[H:P]/r\rfloor\) types even in the presence of nontrivial endomorphism fields. For \(r=1\), a homomorphism from a finite abelian \(q\)-group to a cyclic \(q\)-group has at most the order of the source many possible values as a homomorphism. This follows on decomposing the source into cyclic factors. The product of the indicated \(q\)-parts is therefore valid.

Let \(G\) be an extension for the fixed action, and \(E\) the full preimage of \(P\). Then \(\Phi(E)\) maps onto \(\Phi(P)\), since powers and commutators commute with passage to a quotient. Hence the kernel on Frattini quotients is \(V/(V\cap\Phi(E))\). It follows that the rank increment \(s\) belongs to \([0,r]\), and \(L=V\cap\Phi(E)\) has dimension \(r-s\). At \(u=0\) the only increment is \(r\). Other Sylow ranks are preserved by the quotient map, since its kernel is a \(p\)-group.

The role of \(L\) is local to \(P\). The group \(E/L\) contains \(V/L\) centrally, since \([E,V]\subset V\cap\Phi(E)\). Also \(\Phi(E/L)=\Phi(E)/L\). Choose a linear complement to \(V/L\) in the Frattini quotient of \(E/L\). Its full preimage intersects \(V/L\) trivially, and together they generate \(E/L\). Thus the pushout of the restricted extension class to \(H^2(P,V/L)\) is zero. Exactness at \(H^2(P,V)\) gives at most \(|H^2(P,L)|\) possible restrictions for that \(L\). The simple composition factors of the \(P\)-module \(L\) are trivial lines. The coefficient long exact sequences bound \(|H^2(P,L)|\) by \(|H^2(P,\mathbb F_p)|^{r-s}\). Restriction \(H^2(H,V)\to H^2(P,V)\) is injective because corestriction composed with restriction multiplies by \([H:P]\), a unit on these groups. This transfer identity holds for arbitrary \(H\)-modules. Counting every subspace \(L\) of the right dimension bounds in particular the \(P\)-invariant subspaces that occur. Finally \(H^2(H,V)\) counts extensions with fixed action and identifications of kernel and quotient. Passing to abstract group isomorphism classes only decreases the count. [Brown, §3](https://pi.math.cornell.edu/~kbrown/papers/cohomology_hangzhou.pdf)

## Scalar cohomology and potential

For each feasible nonabelian Sylow subgroup the terms in \(\mathrm{relators}(u,d)\) have the required direction. Write \(k=\log_p|P'|\), \(z=u-d-k\), \(c=\operatorname{cl}(P)\), \(v=d(P'/\gamma_3P)\) and \(\delta=d(P/Z(P))\). The abelianization contributes at most the smaller of \((d-1)(u-k)/2\) and \(\binom d2+\binom z2\) in the exponent of its exterior square. Each tensor layer \(L_i\otimes (P/Z(P))^{ab}\) has log order at most \(\delta\log_p|L_i|\). In class two, writing tensor log order as a sum of products of cyclic heights improves the total to \(v\delta+z(k-v)\) when smaller. The first Jacobi-image deduction is the Kalithasan, Mavely and Thomas dimension bound on the reductions modulo \(p\). The higher deductions come from a different image for each \(i\ge3\) in the Ellis-Wiegold inequality. Their lower bounds \((\delta-i)_+\) hold in every characteristic. Universal coefficients add at most \(d\) after dividing by \(|P'|\). The ranges include every group. All layers down to \(c\) are nonzero, so \(v\le k-c+2\), and \(v\le\binom\delta2\). In class two, the exterior square of the abelianization has exponent at most \(p^{1+\lfloor z/2\rfloor}\), since its second-largest cyclic exponent consumes at least twice its excess beyond one. All these arguments apply to odd \(p\) as well as \(p=2\). [Kalithasan, Mavely and Thomas, Proposition 2.8](https://arxiv.org/html/2309.02793v6#S2) · [Rai, Proposition 2.1 and Theorem 1.1](https://arxiv.org/html/2301.09101#S2)

For the potential calculation put \(F(u,d)=ud(u-d)/2\) and \(R_0=d(2u+1-d)/2\). Dropping all Jacobi deductions in the preceding bound gives
\[
2R\le(d-1)(u+k)+2d\le(d-1)(2u-d)+2d=2R_0-2(u-d).
\]
For an abelian Sylow subgroup the separate bound \(\binom{d+1}{2}\le R_0\) suffices. Expansion gives the polynomial identity

\[
2\{F(u+r,d+s)-F(u,d)\}-2(r-s)R_0
=d(r+s-1)(r-s)+s\{(u+r)(u+r-s)-d(d+2r-s)\}.
\]

The expression in braces on the right increases with \(u\ge d\) and at \(u=d\) equals \(r(r-s)\). If \(0<s<r\), one has \(d\ge1\). For \(r=2,s=1\) the resulting factor \(sr+d(r+s-1)\) is at least four. For \(r\ge3\) it is at least \(3s+s=4s\). At the endpoints \(s=0,r\), the Gaussian costs nothing. In the interior, the Gaussian \({r\brack s}_p\) is at most \(p^{2s(r-s)}\). The pivot patterns inject into the subsets of an \(s\) by \(r-s\) rectangle, and each pattern admits at most \(p^{s(r-s)}\) row-reduced matrices. This proves the required single-step inequality and makes the accumulated potential telescope.

In the action allowance \(A\), each unit of a previously present prime \(p\) costs at most \(\log_2 p/r\) for each unit in the newly attached block of a different prime \(q\). At \(q=2\) a nonzero charge requires \(r\ge2\). Thus a pair of unlike prime units is charged at most once, with the maximum of the two possible directional charges. Fixing the list of block lengths and gains for each prime, expand each block into its copies of that prime. The resulting word determines the interleaving, since the ordered block lengths for that prime are already fixed. This explains the multinomial factor even when consecutive blocks have the same prime. The paths recurrence includes all choices of gains and only introduces overcounts.

## Numerical coverage

Let \(B\) be two raised to the right side of (2), with \(D(e)\) the path count. For a tuple of primes the squared bound is the integer
\[
B^2=
\left(\frac{\Omega(n)!}{\prod_p e_p!}\prod_pD(e_p)\right)^2
\prod_p p^{e_p\lfloor e_p^2/4\rfloor}
\prod_{p<q}\max(p^{2/c_q},q^{2/c_p})^{e_pe_q}.
\]
Here \(c_2=2\) and \(c_q=1\) for odd \(q\), so both bases in each maximum are integers.

The bound (2) uses logarithms in units of \(1/1024\). The baseline prime logarithms are rounded down to enclose all prime tuples for each exponent pattern in a simplex. Its vertices are bounded by rounding the varying coordinate up. For the remaining patterns, apply (2) to each actual prime tuple in the open dyadic interval using upper logarithms. Orders whose bound reaches the threshold \(2^{\lfloor\log_2 H_m\rfloor-1}\) are bounded by the integer recurrence (1) over Sylow ranks. The command `python3 -B mixed_finite.py` prints the residual table, which contains 147 pairs of binary exponent and odd cofactor across the 14 intervals. [Program](mixed_finite.py) · [Residual table](mixed_finite.log)

## Nonsolvable terminal quotients

Stripping an elementary abelian minimal normal subgroup of the solvable radical preserves nonsolvability and replaces the radical by its image. For a quotient with trivial radical, the socle \(S\) is a product of nonabelian simple groups. Any nontrivial centralizer of \(S\) would contain a minimal normal subgroup, which lies in \(S\) and cannot centralize \(S\). Thus the conjugation embedding into \(\operatorname{Aut}S\) contains \(\operatorname{Inn}S\), and its image is exactly the full preimage of its image in \(\operatorname{Out}S\). Socle multiplicities give the symmetric-group factorials in the outer order.

The GAP source explicitly lists every nonabelian simple group through \(10^9>2^{29}\), including those without an entry in its character table library. Below \(2^{29}\) it yields 241 types at 240 distinct orders. Both groups of order 20,160 must be retained. Only \(A_5\) and \(\mathrm{PSL}_2(7)\) have odd part at most 31, respectively 15 and 21. The generated table gives the group order and outer automorphism group order for each type. Form socle multisets in *nondecreasing* type order and retain divisors with \(|S|v<2^{29}\) to obtain 2,229 possible terminal orders. [Order formulas](assets/simple_orders.py) · [Breuer, GAP catalogue and legend](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

The terminal inequality holds for every feasible Sylow rank vector. In the numerical recurrence for \(F(q,\mathbf d)\), retain all sequences of prime letters, add the rank at each prime's first \(d_p\) occurrences, and leave it constant thereafter. For each sequence this provides a legal path with every Gaussian and cohomological factor at least one. Its action factor is exactly the cyclic multiplier in the definition of \(L(q)\). Thus \(F(q,\mathbf d)\ge L(q)\), independently of how many of these numerical paths describe actual groups. A source term \(R(q)\) can be used separately for each rank vector because it already bounds the unrestricted number. The quotient step at least halves the order. The recurrence therefore acquires at most one source coefficient per binary interval, and adding these coefficients suffices. Multiplying the coefficients along a chain would give a different bound.

The command `python3 -B chief_terminals.py` gives the rational constant from the subgroup count below. For \(|\operatorname{Out}S|=u\), use one subgroup for \(v=1,u\), and \(u^{\Omega(v)}\) for every other \(v\mid u\). Every subgroup of order \(v\) can be generated by at most \(\Omega(v)\) elements. With this count for the source terms, the sum of the interval maxima of \(R(q)/L(q)\) is
\[
\frac{2363934477936841883}{117026171324389103868}
<0.020201 .
\]
The largest coefficient is \(1/70\) in the interval containing 60. The argument then applies \(g(n,\mathbf d)\le (1+C)F(n,\mathbf d)\) with this exact \(C<1\). A half-Higman screen suffices for all groups whenever the terminal input covers the order. The charged intervals here stop at \(n<2^{29}\). [terminal calculation](chief_terminals.py) · [Numerical output](chief_terminals.log)
