# Large cyclic-four action at first commutator rank five

Let $P$ have class four and elementary abelianization of rank $d$,
and write $E=P'=\Phi(P)\cong C_4\times C_2^8$. Suppose its first
commutator rank is five. Use the
[binary coordinates for $E$](normal_rank_actions_m27.md),
and write $B=\gamma_3(P)$, $C=\gamma_4(P)$, $L=2E$, and $H=E[2]$.
We have $L\le B\le H$, $\dim B=5$, and $C\le B$ of dimension
$z\in\{1,2,3,4\}$. Each $z$ gives at most two flag orbits,
distinguished by $L\le C$. As in the earlier count, a difference
$M=\tau-1$ is square-zero, maps into $B$, sends $B$ into $C$, and
vanishes on $C$.

Fix a maximal difference rank $r\ge3$ in an action group. If some
rank-$r$ element has norm of rank at least $r$, its cyclic splitting
bound with unrestricted image counts uses exponent
$(10-r)\binom d2+d(10-2r)$. Otherwise every maximal-rank element
has norm rank $r-1$. In this case the candidate count for the
rank-$r$ elements can be reduced.

The doubling map $D=2$ vanishes on $H$ and has image $L$.
If $\operatorname{rank}(M+D)=r-1$, then $T=M(H)$ has dimension
$r-1$, since $M$ has rank $r$ and $H$ has codimension one.
For a fixed $v\notin H$, $M(v)+D(v)\in T$ and $M(v)\notin T$.
Consequently $S=\operatorname{im}M$ contains $L$, and $T$ is a
hyperplane of $S$ with $T\cap L=0$.

Put $j=\dim(S\cap C)$. The choices of $S$ are counted in $B/L$.
When $L\le C$ there are

$$
{z-1\brack j-1}_2{5-z\brack r-j}_2 2^{(z-j)(r-j)}
$$

possibilities. When $L$ is outside $C$, the image of $C$ in $B/L$
has dimension $z$ and meets $S/L$ in dimension $j$, so the count is

$$
{z\brack j}_2{4-z\brack r-1-j}_2 2^{(z-j)(r-1-j)}.
$$

There are $2^{r-1}$ choices of $T$ avoiding $L$ and another
$2^{r-1}$ choices for $M(v)$ in $D(v)+T$. The four coordinates of
$H/B$ have images in $T$. Since $M$ vanishes on $C+S$, the remaining
possible images are those of the $5-z-r+j$ basis vectors of
$B/(C+S)$, in $T\cap C$. This last space has dimension at most
$j-1$ when $L\le C$, and at most $j$ otherwise. Multiplying these
counts bounds the rank-$r$ elements whose norm rank drops.

In the branch where all maximal-rank elements have norm rank $r-1$,
use these candidates together with the unchanged lower-rank lists.
Count action images by ordered bases and use the earlier cohomology
exponent $(10-r)\binom d2+d(11-2r)$. Sum both branches over $r$
and the flag types. The [exact computation](cyclic_four_large_m30.py)
gives log bound $740.636374$ at $d=13$, below $2^{741}$.
