# Class-three seeds with abelianization of excess one

The [integer computation](slack_one_class_three_m30.py) bounds the rank-$d$
class-three profile with derived order $2^k$, first commutator rank
$f$, abelianization $C_4\times C_2^{d-1}$, and $b=k-f\ge3$. For
$(k,f)=(9,5)$ at rank $15$, its base-two logarithm is $979.507002$,
more than $50$ bits below the whole-layer count.

## Frattini groups and their actions

Write $E=P'$, $B=\gamma_3(P)$, and $F=\Phi(P)$. The commutator
pairing makes $E/B$ elementary, since the exterior square of the
abelianization is elementary. The pairing $E/B\times P/P'\to B$
makes $B$ elementary as well. Let $x$ lift an order-four generator
of the abelianization. Then $F=\langle E,x^2\rangle$ is abelian,
since $E$ is abelian and $[E,x]$ is central elementary, so
$[E,x^2]=1$. In the class-two quotient by $B$, the derived group
is elementary, and $[x^2,P]\subseteq B$. Hence $[F,P]=B$.

The conjugation differences are linear maps from
$X=F/(B+2F)$ to $B$. They kill $B$ and $2F$. Products of two
differences vanish, so the action image is a linear space $U$
of maps. Their restrictions to $E/B$ have image span $B$. If
every difference has rank at most one, the maps share either
an image line or a single functional on $X$. The image line
would give $b\le1$. In the functional case the functional
is nonzero on the image of $E/B$ in $X$. Compose it with the
commutator pairing to obtain a nonzero alternating form on
$P/F$. Jacobi forces the wedge product of this form with
$b$ independent linear functions on $P/F$ to vanish, as in
the [elementary abelianization proof](class_three_rank_action_m26.md).
Its wedge kernel has dimension at most two. Thus the maximal
action rank $r$ is at least two.

For $s=\dim U$ there are at least $2^{\max(0,s-r)}$ rank-$r$
members in $U$ by the nonzero minor bound. Count ordered
bases beginning with such a member. Each successive basis
element lies in its [exact pivot neighborhood](class_three_action_m30.md),
with the current span excluded. The computation uses this count and
the unrestricted rank-bounded basis count at every $s$. The
image span condition requires $rs\ge b$.

## Fixed rank and cyclic cohomology

The abelian quotient $Y=F/B$ has $E/B\cong C_2^f$ as an
index-two subgroup. If $Y$ is elementary, $X=Y$ has rank $f+1$.
The pair $(F,B)$ is determined up to isomorphism by the rank $a$
of doubling $D:Y\to B$, since the choices of lifts and their
squares give an abelian presentation. For a maximal-rank action
difference $A$, the fixed subgroup of $1+A$ has order $2^{k+1-r}$
and rank at most $h=k+1-\max(a,r)$. The norm $D+A$ has rank
at least $|a-r|$. If $s>r$, at least two maximal-rank pivots are
available and one differs from $D$, giving norm rank at least one.

Otherwise $Y=C_4\times C_2^{f-1}$ and $X=Y/2Y$ has rank $f$.
Fix an order-four generator and a complementary elementary
space $W$. The fourth power of a lift of the first generator
is a vector $\delta$ in $B$. The squares of lifts from $W$
give a linear map $D_W$ into $B$. If $a=\operatorname{rank}D_W$,
choose a normal form for $D_W$. Changes of basis preserving it
identify the choices of $\delta$ within each of these cases
when present: zero, nonzero in its image, and outside its image.
The resulting abelian presentation accounts for all pairs
$(F,B)$. The doubling image projects onto the subgroup of order
two in $Y$ and contains $\operatorname{im}D_W$, so the fixed
rank is at most $h=\min(k+1-r,k-a)$. The norm projects onto the
same order-two subgroup in $Y$. Its image inside $B$ contains
the image of $D_W+A|_W$. The restriction has rank $r$ or $r-1$
for $A|_W$, so the base-two logarithm of the norm image is at
least $1+\min(|a-r|,|a-r+1|)$.

In either case, if the norm logarithm has lower bound $j$, then
positive cyclic cohomology for this involution has logarithm
at most $c=k+1-r-j$. The cyclic splitting estimate gives the
extension upper bound $2^{h\binom d2+dc}$.

## Basis orbits on the inactive quotient

Put $V=P/F$ and let $K$ be the kernel of its action, of rank
$t=d-s$. Choose an acting pivot $v$ and a complement $L$ to
$K+\langle v\rangle$. Splitting off $\langle v\rangle$ in the
Lyndon, Hochschild and Serre filtration shows that the quotient
of $H^2(V,F)$ by the inflation image from
$H^2(K+L,F^v)$ has size at most $2^{dc}$. Put $M=F^v$. It has
rank at most $h$. The trivial action of $K$ makes the
commutator component of $H^2(K,M)$ an alternating pairing
with values in $M[2]$, and each fiber of that component has
size at most $2^{th}$, by universal coefficients.

Choose a functional on $F[2]$ restricting nontrivially to
$M[2]$, which contains $B$. In a fixed inflation coset, prescribing
the scalar pairing of this functional on $K$ prescribes a
single translate of that scalar pairing for the inflation
classes. For $H^2(K+L,M)$, the remaining two degree-two filtration
terms contribute at most $2^{h\binom{d-t}{2}}$ and
$2^{ht(d-t-1)}$. The restricted group $H^2(K,M)$ contributes
at most $2^{ht+(h-1)\binom t2}$ choices for the prescribed
pairing. Together these bounds give at most
$2^{h\binom d2-\binom t2}$ inflation classes per scalar pairing.

Changing basis on $K$ fixes the action and puts the scalar
pairing in a standard alternating form with one possible
rank among $0,2,\ldots,2\lfloor t/2\rfloor$. Thus the number
of groups per action image is bounded by
$(\lfloor t/2\rfloor+1)2^{h\binom d2+dc-\binom t2}$.

~~~sh
python3 -B slack_one_class_three_m30.py
~~~
