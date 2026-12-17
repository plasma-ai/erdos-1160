# Seven composite odd parts at comparison exponent 26

The [integer computation](solvable_odd_heavy_m26.py) bounds the combined
solvable count at the following orders by $2^{969}$. This is less than
one sixteenth of the Higman lower bound on $g(2^{26})$ with rank 17 and
Frattini dimension 9.

| Sylow 2 exponent | Odd parts |
| ---: | --- |
| 19 | 75, 81, 99 |
| 18 | 135, 189, 225, 243 |

The count uses the established rank bounds for Sylow 2-subgroups of
order $2^{18}$ and $2^{19}$.
[Order 786432](order_786432.md)
· [Order 1572864](order_1572864.md)

## Counting the quotients

For a solvable group $G$ of order $2^a h$ with $h$ odd, write $P=O_2(G)$
and $Q=G/P$. Then $O_2(Q)=1$. Let $|Q|=2^j h$ and let $A=F(Q)$ be its
Fitting subgroup. The group $A$ is nontrivial, nilpotent and of odd order.
The self-centralizing property of the Fitting subgroup yields an embedding
$Q/A\hookrightarrow\operatorname{Out}(A)$.
[Smith, Theorem 1.4.2](https://homepages.math.uic.edu/~smiths/book.pdf)

For each prime $p\mid h$, let $e_p=v_p(|A|)$ and $w_p=v_p(h)-e_p$.
Enumerate all choices of the exponents $e_p$ and the ranks $r_p$ of the
nontrivial Sylow subgroups $A_p$ of $A$. The Sylow subgroups of $A$ are
characteristic, so its automorphism group is the product of their
automorphism groups. For each nontrivial $A_p$, the Frattini kernel acts
freely on the tuples lifting a fixed basis of $A_p/\Phi(A_p)$. Its order
divides $p^{r_p(e_p-r_p)}$. Therefore $|\operatorname{Out}(A)|$ divides

$$ B=\prod_{p\mid |A|} p^{r_p(e_p-r_p)}|\operatorname{GL}(r_p,p)|. $$

There is one possible Sylow group at rank $1$ or $e_p$. For intermediate
ranks use the complete table count at order $p^{e_p}$.
[Horn's group-count table](https://groups.quendi.de/)

For $j\ge1$, enumerate only the profiles where $2^j\prod_p p^{w_p}$
divides $B$. Conjugate the Sylow 2-subgroup of the image of $Q/A$ into a
fixed Sylow 2-subgroup of $\operatorname{Out}(A)$, giving at most $B_2^j$
generator tuples. For each $p$ with $w_p>0$, choose a Sylow $p$-subgroup
of $\operatorname{Out}(A)$ and a tuple of $w_p$ elements in it. There are
at most $B B_p^{w_p-1}$ choices, since the number of Sylow $p$-subgroups
is bounded by the index of one. The chosen Sylow subgroups of $Q/A$
generate its image, because their orders have least common multiple
$|Q/A|$.

For fixed $A$ and the embedded $Q/A$, the possible extensions with that
outer action are bounded by $|H^2(Q/A,Z(A))|$. The primary components
of $Z(A)$ are invariant under the action. For the $p$-primary component,
restriction to a Sylow $p$-subgroup is injective by transfer. That subgroup
has a polycyclic presentation with at most $w_p(w_p+1)/2$ relators.
With a fixed action, each relator value has at most $p^{e_p}$ choices.
Multiplying over $p$ gives the extension factor
$\prod_{p\mid |A|} p^{e_p w_p(w_p+1)/2}$. Summing over the admissible
profiles bounds the number of possible quotients $Q$ for each $j\ge1$.
[Brown, Lectures on the Cohomology of Groups, §3](https://pi.math.cornell.edu/~kbrown/papers/cohomology_hangzhou.pdf)

## Counting the extensions

For $j=0$, the Sylow 2-subgroup $S$ is normal and Schur–Zassenhaus gives
$G=S\rtimes Q$. Use the complete table count for $Q$ of order $h$.
For a fixed $S$ of rank $d$, let $L=|\operatorname{GL}(d,2)|$ and
$U=2^{d(a-d)}L$. The automorphism order of $S$ divides $U$ by the
Frattini argument above. For each $p\mid h$, the Sylow $p$-subgroup of
$Q$ requires at most $v_p(h)$ generators and its image lies in a Sylow
$p$-subgroup of $\operatorname{Aut}(S)$, of order at most $L_p$. If
$L_p=1$, this image is trivial. Each other prime contributes a factor
$U L_p^{v_p(h)-1}$ to the count of image tuples. For one such prime,
conjugate the image into a fixed Sylow $p$-subgroup of
$\operatorname{Aut}(S)$ and use $L_p^{v_p(h)}$. The computation chooses the
smallest $L_p>1$ for this conjugacy reduction.

For $j\ge1$, use the fixed-Sylow encoding and count the possible induced
module summands by multisets as in the exponent-25 comparison. With a
fixed quotient $Q$ and fixed Sylow 2-subgroup $S$ of rank $d$, the
extension count is at most

$$ 2^{jd+(a-j)d_0}\binom{(h+1)d_0}{d_0},\qquad
   d_0=\min(a-j,1+2^j(d-1)). $$

Multiply the extension bound by the quotient count and the number of
choices of $S$ at rank $d$. Add over $d$ and $j$ to obtain the result.
[Fixed-Sylow encoding and multiset refinement](cofactors_81_243_m25.md#extensions-for-a-fixed-sylow-subgroup)
