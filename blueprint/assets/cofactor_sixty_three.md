# Nonsolvable groups of odd part 63

For $9\le m\le103$, the cumulative number of groups of order below
$2^m$ with odd part 63 and a nonabelian simple composition factor
is below $g(2^m)/256$. There are no such groups for $m<9$.

## Quotients by the normal 2-core

Let $P=O_2(G)$, $Q=G/P$, and $R$ be the solvable radical of $Q$.
Each nonabelian simple group has odd part at least 15 by the
odd-order theorem and Burnside's two-prime theorem. Thus $Q/R$ has
exactly one simple socle factor $T$, whose odd part divides 63.
The [small odd-part catalogue](small_odd_simple_catalogue.md)
gives $T=\operatorname{PSL}_2(7)$ or $\operatorname{PSL}_2(8)$,
of orders 168 and 504, respectively. In the second case the odd
part of $T$ is already 63 and its outer group has order 3. It
follows that $Q=Q/R=T$, since $R$ is a normal 2-subgroup of $Q$
and any larger almost-simple quotient has odd part 189.
[ATLAS, $L_2(8)$](https://brauer.maths.qmul.ac.uk/Atlas/lin/L28/L28.html)

For $T=\operatorname{PSL}_2(7)$, the quotient $L=Q/R$ is $T$ or
$\operatorname{PGL}_2(7)$. Here $R$ has odd part 3 and $O_2(R)=1$.
The Fitting subgroup of $R$ is therefore cyclic of order 3. It
centralizes only itself in $R$, so $R$ is $C_3$ or $S_3$.
If $R=S_3$, every automorphism of $R$ is inner and $Z(R)=1$.
The map $C_Q(R)\to Q/R$ is then an isomorphism and $Q=R\times L$.

If $R=C_3$, the preimage $E$ of $T$ in $Q$ centralizes $R$ because
$T$ has no nontrivial map to $\operatorname{Aut}(C_3)=C_2$. The
Schur multiplier of $T$ is $C_2$, so the perfect group $T$ has
no nontrivial central extension by $C_3$. In particular
$E\cong C_3\times T$ and $K=[E,E]\cong T$ is normal in $Q$.
The natural map $Q\to Q/R\times Q/K$ is injective with image
the fibre product over $Q/RK$. If $L=T$ this is a direct product.
If $L=\operatorname{PGL}_2(7)$ the group $Q/K$ is $C_6$ or $S_3$.
Thus $Q$ is $C_3\times L$ or $C_3\rtimes L$, with the nontrivial
action in the latter case given by $L/T=C_2$.
[ATLAS, $L_2(7)$ and $\operatorname{PGL}_2(7)$](https://brauer.maths.qmul.ac.uk/Atlas/lin/L27/L27.html)

## Extensions

For a kernel $P$ of order $2^n$ and Frattini rank $d$, write
$w=n-d$ and $V=P/\Phi(P)$. For an involution of $Q$, choose a
lift $x$. Its action on $V$ is an involution, including the
identity, and the square $x^2$ lies in $P$. For a square-zero
map of rank $k$ on $V$, the square has at most $2^{n-k}$ choices
because it is fixed by $x$ and its image lies in a subspace of
dimension $d-k$. The action lifts from $V$ to $P$ in at most
$2^{dw}$ ways. Put
$$
I(d)=\sum_{k=0}^{\lfloor d/2\rfloor}
\genfrac{[}{]}{0pt}{}{d}{k}_2
\prod_{i=0}^{k-1}(2^{d-k}-2^i)\,2^{d-k}.
$$
This makes the aggregate cost of the action and square at most
$2^{dw+n-d}I(d)$.
[Odd part 21 extension calculation](nonsolvable_cofactor_twenty_one_small.md)

The ATLAS presentation of $\operatorname{PSL}_2(8)$ has an
involution generator $x$, a generator $y$ of order 3, the
relator $(xy)^7$, and one more relator. Choose lifts of $y$
and $xy$ of orders 3 and 7. Set the lift of $x$ to their
prescribed product. Normalize the order-seven action into
a fixed Sylow 7-subgroup of $\operatorname{Aut}(P)$.
Recording this action and that of $x$ also determines the
action of $y$. The two unfixed relators are the square of $x$
and the fourth relation.
[ATLAS, $L_2(8)$ presentation](https://brauer.maths.qmul.ac.uk/Atlas/lin/L28/L28.html#pres)

For the $L$ branches, take its ATLAS generators $x,y$ of orders
2 and 3 and its four defining relators. Add $t$ for the order-three
generator of $R$. The group on $y,t$ is $C_3^2$ in every branch.
For $R=C_3$, add three relators expressing $t^3=1$, commutation
with $y$, and the conjugation rule by $x$. For $R=S_3$ use the
three relators for $S_3$ on $t$ and its involution $u$, and four
commutators expressing that $x,y$ commute with $t,u$.
[ATLAS, $L_2(7)$ and $\operatorname{PGL}_2(7)$ presentations](https://brauer.maths.qmul.ac.uk/Atlas/lin/L27/L27.html#pres)

Choose commuting lifts of $y,t$ of order 3 by the Schur–Zassenhaus
theorem in the preimage of $C_3^2$. Conjugating in
$\operatorname{Aut}(P)$ places their actions in a fixed Sylow
3-subgroup. The resulting actions cost at most
$|\operatorname{GL}(V)|_3^2$, since the Frattini kernel is a
2-group. This simultaneously fixes the cubes of both lifts
and their commutator. The remaining relators number four
if $R=C_3$ and eight if $R=S_3$. One or two of those
relators are the squares of the involution lifts, respectively.

If $b=\lceil\log_2|Q|\rceil$, $p$ is the marked odd prime,
$\ell$ counts the recorded marked actions, $i$ counts the
involution lifts, and $v$ counts the remaining relators,
the overall upper bound above this kernel is
$$
|\operatorname{GL}(d,2)|_p^\ell I(d)^i
      2^{i(dw-d)+vn}.
$$
The lifted actions and relator values specify an extension by
adjoining them to a presentation of $P$. The six tuples
$(b,p,\ell,i,v)$ in the [program](cofactor_sixty_three.py) are

| Quotient | Tuple |
| --- | --- |
| $\operatorname{PSL}_2(8)$ | $(9,7,1,1,2)$ |
| $C_3\times\operatorname{PSL}_2(7)$ | $(9,3,2,1,4)$ |
| $C_3\times\operatorname{PGL}_2(7)$ | $(10,3,2,1,4)$ |
| $C_3\rtimes\operatorname{PGL}_2(7)$ | $(10,3,2,1,4)$ |
| $S_3\times\operatorname{PSL}_2(7)$ | $(10,3,2,2,8)$ |
| $S_3\times\operatorname{PGL}_2(7)$ | $(11,3,2,2,8)$ |

## Finite comparison

Apply the same pointwise minimum of the fixed-rank absolute
bound and the exact Gaussian relative bound as in the
[odd part 21 comparison](nonsolvable_cofactor_twenty_one_small.md).
The kernel exponents satisfy $n+b\le m$, so ranks through kernel
order $2^{94}$ suffice. The computation sums rounded rational ratios
and checks every $9\le m\le103$. The largest ratio bound is
$3/2097152$, at $m=9$.

From the directory containing this file, generate ranks with the shared generator and run

These commands use [`nonsolvable_cofactor_twenty_one_ranks.cpp`](nonsolvable_cofactor_twenty_one_ranks.cpp).

~~~sh
asset_dir=.
clang++ -std=c++17 -O3 -I "$asset_dir" "$asset_dir/nonsolvable_cofactor_twenty_one_ranks.cpp" -o ./erdos1160_odd_part_63_ranks
./erdos1160_odd_part_63_ranks 94 | python3 -B "$asset_dir/cofactor_sixty_three.py"
~~~
