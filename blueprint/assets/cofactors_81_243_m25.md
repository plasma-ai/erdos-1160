# Solvable groups with odd parts 81 and 243 at m=25

The [integer computation](cofactors_81_243_m25.py) bounds the combined solvable count
at orders $2^{18}\cdot81$ and $2^{17}\cdot243$ by $2^{861}$. It uses the
established Sylow rank bounds from the comparisons at
[393216](order_393216.md)
and [786432](order_786432.md).

## Quotients by the normal 2-subgroup

Let $G$ be a solvable group of order $2^a3^b$. Put $P=O_2(G)$ and $Q=G/P$.
Then $O_2(Q)=1$, since any normal 2-subgroup of $Q$ lifts to a normal
2-subgroup of $G$. Write $|Q|=2^j3^b$. Its nontrivial Fitting subgroup $A$
is therefore a 3-group. The self-centralizing property of the Fitting
subgroup gives an embedding $Q/A\hookrightarrow\operatorname{Out}(A)$.
[Smith, Theorem 1.4.2](https://homepages.math.uic.edu/~smiths/book.pdf)

Suppose $|A|=3^e$ and $A$ has Frattini rank $r$. The kernel of the action
of $\operatorname{Aut}(A)$ on $A/\Phi(A)$ is a 3-group of order dividing
$3^{r(e-r)}$. Indeed, it acts freely on the tuples of lifts of a fixed
basis, because each such tuple generates $A$. Thus

$$ B=3^{r(e-r)}|\operatorname{GL}(r,3)| $$

is a multiple of $|\operatorname{Out}(A)|$. At ranks $1$ and $e$ there
is a unique possible $A$, and at other ranks the complete table count of
groups of order $3^e$ suffices. [Horn's group-count table](https://groups.quendi.de/)

Write $w=b-e$ and discard profiles with $3^w\nmid B$. Conjugate the
Sylow 2-subgroup of $Q/A$ into a fixed Sylow 2-subgroup of
$\operatorname{Out}(A)$. There are at most $B_2^j$ choices for its
generators. When $w>0$, choose a Sylow 3-subgroup of
$\operatorname{Out}(A)$ and at most $w$ generators in it. The number of
choices is at most $B B_3^{w-1}$ because the number of Sylow 3-subgroups
is at most $|\operatorname{Out}(A)|/|\operatorname{Out}(A)|_3$. When $w=0$
there is one choice. The two Sylow subgroups generate $Q/A$.

For each embedded subgroup $Q/A$, the extensions of $A$ with the
specified outer action are bounded by $|H^2(Q/A,Z(A))|$. Restriction
to a Sylow 3-subgroup is injective on this cohomology by transfer. A
3-group of order $3^w$ has a polycyclic presentation with at most
$w(w+1)/2$ relators. Each may take any of at most $3^e$ values for a
fixed action on the center. Multiplying by $3^{ew(w+1)/2}$ and summing
over $e,r$ bounds the possible types of $Q$ for each $j\ge1$.
[Brown, Lectures on the Cohomology of Groups, §3](https://pi.math.cornell.edu/~kbrown/papers/cohomology_hangzhou.pdf)

## Extensions for a fixed Sylow subgroup

For $j=0$, the Sylow 2-subgroup $S=P$ is normal. Schur–Zassenhaus
gives $G=S\rtimes Q$, where $Q$ has order $3^b$. For each $Q$, conjugate
the action into a fixed Sylow 3-subgroup of $\operatorname{Aut}(S)$.
If $d$ is the Frattini rank of $S$, this gives at most
$|\operatorname{GL}(d,2)|_3^b$ actions since $Q$ needs at most $b$
generators and the Frattini kernel of $\operatorname{Aut}(S)$ is a 2-group.

For $j\ge1$, fix a type of $Q$ and a Sylow 2-subgroup $S$ of $G$ of
Frattini rank $d$. The [fixed-Sylow encoding](all_group_moderate_odd_part.md#a-fixed-sylow-encoding)
uses at most $2^{jd}$ choices of the projection of $S$ onto a fixed Sylow
2-subgroup $T$ of $Q$. This fixes its kernel $P$ and the restriction to
$T$ of the outer action on $P$. If $P$ has Frattini rank $d_0$, Schreier's
bound and the order of $P$ give

$$ d_0\le\min(a-j,1+2^j(d-1)). $$

The induced module in the fixed-Sylow argument has dimension $3^b d_0$
and hence at most $3^b d_0$ indecomposable types. A direct summand of
dimension $d_0$ is specified up to isomorphism by the multiset of its
indecomposable summands, by Krull–Schmidt. It has at most $d_0$
summands, so pad with a dummy type and count at most
$\binom{(3^b+1)d_0}{d_0}$ such multisets. The fixed-Sylow encoding gives
at most $2^{(a-j)d_0}$ lifts for each module isomorphism type and at
most one extension for each resulting outer action. Thus there are
at most

$$ 2^{jd+(a-j)d_0}\binom{(3^b+1)d_0}{d_0}. $$

This expression increases with $d_0$ for fixed $j,d$. For the binomial
factor, increasing $d_0$ by one allows each old subset to gain the same
new element. The computation therefore uses the Schreier and order upper
bound. Multiply by the quotient census and the number of choices of $S$
at rank $d$, then sum over the ranks and $j$ with the normal Sylow
contribution.
