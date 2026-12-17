# A bound on the 2-part outside the normal 2-core

For a positive integer $n$, write $n_2$ and $n_{2'}$ for its 2-part
and odd part. For every nonabelian finite simple group $T$,
$$
2|\operatorname{Aut}(T)|_2\le |T|_{2'}^{6/5}.
\tag{1}
$$
Consequently, for a finite group $Q$ with $O_2(Q)=1$, if $R$ is its
solvable radical, then
$$
\log_2 |Q|_2\le \frac85\log_2 |R|_{2'}+
\frac65\log_2|Q/R|_{2'}\le\frac85\log_2|Q|_{2'}.
\tag{2}
$$
In particular this applies to $Q=G/O_2(G)$. If $G$ is nonsolvable,
$Q/R$ has a nonabelian simple composition factor. Its order is even by
the odd-order theorem and has at least two distinct odd prime divisors
by Burnside's theorem. Thus $|Q/R|_{2'}\ge15$, so (2) improves its last
bound by at least $(2/5)\log_2 15$.

## The simple group bound

The alternating, sporadic, and Tits cases are checked separately.
[Alternating and sporadic groups and the Tits group](simple_order_balance_sporadic.md)

Use $q=p^f$ and $L=\log_2q$. The ordinary Lie families have a group
order $q^N\prod_i(q^{k_i}\pm1)/D$, with $r$ factors,
$\sum_i k_i=N+r$, $k_i\ge2$, $N\ge r(r+1)/2$, and $D\le r+1$.
Here ordinary families include the standard untwisted types and the
unitary, twisted even orthogonal, and twisted $E_6$ types. We handle
triality, Suzuki, and Ree directly. The order and outer automorphism
tables give $|\operatorname{Out}(T)|=D f c$ with $c_2\le2$.
This formulation lets the diagonal factor cancel in
$|\operatorname{Aut}(T)|_2$. In twisted cases $c$ incorporates the
field degree multiplier from the tables. The nonsimple small groups
whose derived subgroup is simple give one of the small isomorphisms
$B_2(2)'\cong A_6$, $G_2(2)'\cong\operatorname{PSU}_3(3)$,
${}^2G_2(3)'\cong\operatorname{PSL}_2(8)$, or the Tits group.
[Byott, Tables 1 to 4](https://nyjm.albany.edu/j/2015/21-40p.pdf) · [Gorenstein, Lyons and Solomon, The Classification of the Finite Simple Groups, Number 3](https://doi.org/10.1090/surv/040.3)

### Odd characteristic

The odd part of the group order is at least $q^N$, because the
diagonal factor is prime to $p$. For any $k\ge2$ and sign,
$$
v_2(q^k\pm1)\le \log_2(q+1)+v_2(k).
$$
For odd $k$ this is the formula $v_2(q^k\pm1)=v_2(q\pm1)$.
For even $k$, the plus sign has valuation one, while the minus sign
has valuation $v_2(q-1)+v_2(q+1)+v_2(k)-1$. Exactly one of $q-1,q+1$
has valuation one.
[Burness and Huang, Lemma 2.4](https://doi.org/10.1016/j.jalgebra.2025.11.003)

Since $\log_2(q+1)\le L+1/2$ and $v_2(f)\le f-1\le (2/3)L-1$,
writing $\sigma=\sum_i v_2(k_i)$ gives
$$
\log_2(2|\operatorname{Aut}(T)|_2)
\le (r+2/3)L+r/2+\sigma+1.
$$
If $r\ge4$, then $\sigma\le (N+r)/2$. The gap below $(6/5)NL$
is at least $(13/10)N-(5/2)r-2$ using $L\ge3/2$. This is
positive for $r\ge4$ by substituting $N\ge r(r+1)/2$.
For $r=3$, the type $A_3$ and its twist have $N=6,\sigma=3$,
and the bound follows from $L>19/12$. The types $B_3,C_3$
have $N=9,\sigma=4$ and the bound holds already at $L=3/2$.

For $r=2$, type $G_2$ has $N=6,\sigma=2$, which works at
$L=3/2$. Triality has the same two binomial factors, an additional
odd factor $q^8+q^4+1$, and $N=12$, so the same argument applies.
For $B_2,C_2$, $N=4,\sigma=3$, so the gap is at least
$(32/15)L-5>0$ for $q\ge7$. For $A_2$ and its twist,
$N=3,\sigma=1$, so it is at least $(14/15)L-3>0$ for $q\ge11$.
The smaller order formulas give the following pairs
$(2|\operatorname{Aut}(T)|_2,|T|_{2'})$.

| $q$ | $\operatorname{PSL}_3(q)$ | $\operatorname{PSU}_3(q)$ | $\operatorname{PSp}_4(q)$ |
| ---: | ---: | ---: | ---: |
| 3 | 64, 351 | 128, 189 | 256, 405 |
| 5 | 128, 11625 | 64, 7875 | 256, 73125 |
| 7 | 128, 58653 | 512, 44247 | |
| 9 | 1024, 331695 | 256, 1330425 | |

For $\operatorname{PSL}_2(q)$ of odd characteristic,
$2|\operatorname{Aut}(T)|_2\le4f(q+1)$, while
$|T|_{2'}\ge q(q-1)/2$. For $q\ge11$, one has $q-2\ge8f$.
This is immediate for $f=1,2$, since $f=2$ forces $q\ge25$
in this range. For $f\ge3$, use $q\ge3^f\ge8f+2$ by induction.
It follows that $4f(q+1)\le q(q-1)/2$. The small simple cases
$q=5,7,9$ have pairs $(16,15),(32,21),(64,45)$, which satisfy (1)
by taking fifth powers. For the small Ree groups ${}^2G_2(q)$,
$q=3^f\ge27$ with $f$ odd. The order formula gives
$2|\operatorname{Aut}(T)|_2=16$ and $|T|_{2'}\ge q^3$.

### Characteristic two

For the ordinary Lie families, each order factor is at least
$(3/4)q^{k_i}$ and the diagonal factor $D$ is odd. Hence
$$
\log_2|T|_{2'}\ge (N+r)L-5r/12-\log_2 D,
\quad
\log_2(2|\operatorname{Aut}(T)|_2)\le NL+v_2(f)+2.
$$
Here $\log_2(4/3)<5/12$, and $L=f$. For $q\ge4$ and $r\ge2$,
use $v_2(f)\le L-1$. The gap in (1) is at least
$$
(N/5+6r/5-1)L-r/2-(6/5)\log_2D-1.
$$
This is nonnegative for $r=2$ by $N\ge3$, $L\ge2$, and
$\log_2D\le\log_2 3<5/3$. For $r\ge3$, use
$\log_2D\le(r+1)/2$ and $L\ge2$ to bound the expression below by
$2N/5+13r/10-18/5>0$.

At $q=2$, the gap lower bound is
$N/5+7r/10-(6/5)\log_2D-2$. For $r\ge5$, it is at least
$N/5+r/10-13/5>0$. For $r=4$, it is positive by
$N\ge10$ and $\log_2 D\le\log_2 5<7/3$. For $r=3$, the
listed ordinary families have $D=1$, which suffices. The rank-two
simple case $\operatorname{PSL}_3(2)\cong\operatorname{PSL}_2(7)$
was already checked, and the other ordinary rank-two groups at $q=2$
are nonsimple. In characteristic two, triality satisfies the same
lower bound on $|T|_{2'}$ with $N=12,r=2,D=1$, because its three
order factors give $|T|_{2'}\ge(3/4)^2 q^{16}$. This fits the same
numerical inequalities, including at $q=2$.

For $T=\operatorname{PSp}_8(2)$, the ATLAS gives $|T|=2^{16}\cdot722925$
and $|\operatorname{Out}(T)|=1$. Thus
$2|\operatorname{Aut}(T)|_2=131072<722925=|T|_{2'}$, which gives (1).
[ATLAS, $\operatorname{PSp}_8(2)$](https://brauer.maths.qmul.ac.uk/Atlas/v3/clas/S82/)

For $\operatorname{PSL}_2(q)$ with $q=2^f\ge8$, the numerator
is at most $2qf\le q(q-1)<q^2-1=|T|_{2'}$. The case $q=4$ is
$A_5$. For Suzuki groups ${}^2B_2(q)$, $f$ is odd and $q\ge8$,
so $2|\operatorname{Aut}(T)|_2=2q^2$ and
$|T|_{2'}=(q^2+1)(q-1)$. For ${}^2F_4(q)$ with $q\ge8$, $f$ is
again odd, so $2|\operatorname{Aut}(T)|_2=2q^{12}$, while the four
odd factors give $|T|_{2'}\ge q^{14}/16$. These inequalities finish (1).

## Passage to arbitrary groups

The solvable radical $R$ of $Q$ has $O_2(R)=1$ because that
subgroup is characteristic in $R$ and normal in $Q$. The Fitting
subgroup of $R$ has odd order. The self-centralizing property of the
Fitting subgroup and the odd-prime Sylow automorphism bound give
$|R|_2\le |R|_{2'}^{8/5}$ as in the solvable case.
[Solvable Fitting bound](solvable_moderate_odd_part.md#counting-groups-above-one-sylow-2-subgroup)

The radical-free group $Q/R$ embeds into the automorphism group of
its socle. Write that socle as a product of nonabelian simple groups,
with isomorphism types $T_i$ of multiplicity $t_i$. The 2-part of the
automorphism group of the socle is
$\prod_i |\operatorname{Aut}(T_i)|_2^{t_i}(t_i!)_2$. Since
$(t_i!)_2\le2^{t_i}$, (1) bounds this 2-part by the odd part of the
socle to the power $6/5$, hence by $|Q/R|_{2'}^{6/5}$.
Multiplying with the radical bound proves (2).
