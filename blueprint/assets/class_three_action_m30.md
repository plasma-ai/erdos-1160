# Exact pivot-neighborhood counts for class-three seeds

Use the class-three setup from the
[earlier action count](class_three_rank_action_m26.md).
The derived group $E$ has order $2^k$, the third layer $B$ has
rank $b=k-f\ge3$, and $F=E/B$ has rank $f$. For elementary
abelianization, action differences form a linear subspace
$U\subseteq\operatorname{Hom}(F,B)$ whose image span is all of
$B$. Doubling is a linear map $D:F\to B$. Maximal action rank
one is ruled out by Jacobi.

## One pivot of arbitrary rank

Fix a rank-$r$ action difference $J$. Let $N_{u,v}$ count triples
consisting of a map $M$ and spaces $X,Y\subseteq B$ of dimensions
$u,v$ that contain $\operatorname{im}M$ and
$\operatorname{im}(M+J)$, respectively. Here $0\le u,v\le r$.
If $\dim(X\cap Y)=t$, then $S=X+Y$ has dimension $w=u+v-t$ and
contains $\operatorname{im}J$. Count $S$, $X$, and $X\cap Y$ by
$$
{b-r\brack w-r}_2{w\brack u}_2{u\brack t}_2.
$$
Choose the complementary subspace $Y/(X\cap Y)$ in
$S/(X\cap Y)$ in $2^{(u-t)(v-t)}$ ways. For a basis vector of
$F$, its image under $M$ must lie in the intersection of $X$
with one translate of $Y$. This intersection has exactly
$2^t$ elements since $S$ contains the image of $J$. Thus the
remaining factor is $2^{ft}$.

Write $A_{i,j}$ for the exact number of maps with ranks $i,j$
for $M,M+J$. Each such map contributes
${b-i\brack u-i}_2{b-j\brack v-j}_2$ triples to $N_{u,v}$ when
$i\le u$ and $j\le v$. This gives a triangular recurrence for
$A_{u,v}$ by subtracting all strictly smaller rank pairs. The
sum of $A_{u,v}$ over $0\le u,v\le r$ gives the exact number
of matrices of rank at most $r$ before and after adding $J$.
The code applies this neighborhood bound to ordered basis
completions with a rank-$r$ first element and divides by the
standard lower bound on the number of such ordered bases.
A rank-$r$ minor on an $s$-space has at least
$2^{\max(0,s-r)}$ nonzero values, by its degree at most $r$.

## Choosing a larger norm

The action-space count is independent of which pivot supplies
the cohomology estimate. If doubling and maximal action rank
are both $r$ and $s>r$, there are at least two rank-$r$ action
differences by the minor count. Choose one distinct from $D$,
giving a nonzero norm. For maximal rank two, use the stronger
norm choice in the
[five-by-five action count](normalized_class_three_m29.md).
Writing $a=\operatorname{rank}D$, the argument works for arbitrary
width $b\ge3$. If $b-a\ge3$, the projected action space modulo
$\operatorname{im}D$ has a rank-two element by Jacobi, so some
norm has rank at least two. If $a<b$, some rank-two action
pivot has image outside $\operatorname{im}D$, so that norm has
rank at least $a-1$. Take the maximum of the applicable bounds
and the triangle lower bound $|a-r|$.

For an action with deviation rank $r$ and norm rank at least $h$,
its fixed subgroup has order $2^{k-r}$ and positive cyclic
cohomology orders at most $2^{k-r-h}$. Use the previous cyclic
splitting bound for extensions. The exact rank and norm
counts are in [the computation](class_three_action_m30.py).

## Two pivots for the five-by-five case

When $f=b=5$ and the maximal action rank is two, normalize a
pivot $J$ with large norm along with the doubling map as before.
Let $S$ be the set of 7,912 neighbors of $J$ of rank at most two.
For any other rank-two difference $K$ in the same action image,
every subsequent basis element belongs to $S\cap(S+K)$.
The [two-pivot computation](two_pivot_action_m30.py) computes this
intersection for each of the rank-two neighbors other than $J$.
Binary row operations fixing $J$ preserve $S$, so the computation
can canonicalize $K$ before computing its intersection size.
It retains the number of matrices represented by each canonical
matrix as a multiplicity.

In an image of dimension $s\ge3$ there are at least
$2^{s-2}-1$ eligible second pivots, by the rank-two minor count.
For each such $K$, the number of ordered basis completions is
$|\operatorname{GL}(s,2)|/((2^s-1)(2^s-2))$. The computation counts
these completions using the size of $S\cap(S+K)$ minus the size
of the current span at each step, then divides by the lower
bound on total completions. Summing over normalized doubling
orbits gives the rank-two contribution. The estimate above
covers all higher maximal action ranks. For $d=13$, the complete
five-by-five seed bound has base-two logarithm $733.768686$.
