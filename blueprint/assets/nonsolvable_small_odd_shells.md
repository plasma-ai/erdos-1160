# Nonsolvable shells with small odd parts

Write a nonsolvable group order as $2^a h$ with $h$ odd. For
$56\le m\le102$, fewer than $g(2^m)/128$ groups of order below
$2^m$ have $h<1024$ and $h\ne15,21$. The same bound starts at
$m=47$ if the count also omits $h=45,63$. For $65\le m\le102$, the
upper ratios for these two counts are $2^{-560}$ and $2^{-1146}$,
respectively. The quotient census and extension estimate apply
at every source exponent $a$.

## Quotient census

Let $Q=G/O_2(G)$ and let $R$ be its solvable radical. Write
$2^j h=|Q|$ and $2^t l=|Q/R|$, with $l$ odd, and put $k=h/l$.
Every nonabelian simple factor $L$ of the socle of $Q/R$ has
odd order part at most 1023. The simple-order inequality
$2|\operatorname{Aut}(L)|_2\le |L|_{2'}^{6/5}$ gives
$|L|\le |L|_{2'}^{11/5}/2<2^{21}$. Thus the simple types
are covered by the earlier catalogue. A socle has at most two simple
factors here, since each has odd part at least fifteen and
$15^3>1023$.
[Simple-order inequality](simple_order_balance.md) ·
[Catalogue through order $2^{21}$](nonsolvable_2097152.md)

For each multiset of one or two simple factors, form the socle $S$
and its outer automorphism order $o$ from the individual outer
orders and the factorials of the repeated-type multiplicities.
A radical-free group with this socle embeds in
$\operatorname{Aut}(S)$, so its outer index $i$ divides $o$.
For fixed $i$, use the upper multiplicity $o^{\Omega(i)}$ from
generating tuples. Keep only candidate quotient orders with odd
part at most 1023. This gives 62 candidate radical-free
quotient orders.

The 2-core of $R$ is characteristic in $R$, so it is normal in $Q$
and must be trivial. The Fitting subgroup of $R$ therefore has odd
order. By the self-centralizing Fitting theorem, $R/F(R)$ embeds
in $\operatorname{Out}(F(R))$. If $k=\prod_p p^{e_p}$, then
$$
j-t=v_2(|R|)\le \sum_{p\mid k}v_2(|\operatorname{GL}(e_p,p)|),
$$
using the Frattini action on each odd Sylow subgroup of $F(R)$.
Thus for each candidate order of $Q/R$ with odd part dividing
$h$, the computation knows the full interval of possible values of
$j$. For each such pair use the fixed-radical-quotient bound at
order $2^j h$, multiplying by the candidate multiplicity.
Sum over possible quotients to obtain the upper count $C(h,j)$.
The recurrence counts extensions with any 2-core. Excluding $h=15,21$
leaves 57 eligible odd parts and 261 pairs $(h,j)$, each with $j\le10$.
Excluding $h=45,63$ as well leaves 55 odd parts and 254 pairs.
[Fixed-radical-quotient recurrence](fixed_radical_quotient.md)

## Joint Sylow action bound

Fix a Sylow 2-subgroup $S$ of order $2^a$ and rank $d$ and a
quotient $Q$ of order $2^j h$. An epimorphism from $S$ to a
chosen Sylow subgroup $T$ of $Q$ has at most $2^{jd}$ choices.
It specifies the normal core $P=O_2(G)$ inside $S$, its outer
$T$-action, and the restriction of the extension to $T$.
Set $n=a-j$ and let $d_0$ be the rank of $P$. Write $V=P/\Phi(P)$.
[Fixed-Sylow encoding](all_group_moderate_odd_part.md#a-fixed-sylow-encoding)

Any extension of the specified linear $T$-action to $Q$ occurs
as a direct summand of the fixed $hd_0$-dimensional induced
module. The splitting uses odd index. Over $\mathbb F_2$, the
only one-dimensional type is trivial. There are at most
$\lfloor hd_0/2\rfloor$ types of nontrivial indecomposable
summands in the induction, and a $d_0$-dimensional summand
chooses at most $\lfloor d_0/2\rfloor$ of these with
multiplicity. Its number of trivial summands follows from its
dimension. Thus the number of ambient module types is at most
$$
\binom{\lfloor hd_0/2\rfloor+\lfloor d_0/2\rfloor}{\lfloor d_0/2\rfloor}
\le (3(h+1))^{d_0/2}.
$$
Indeed $\binom Nj\le(eN/j)^j$, and $x\log(eN/x)$ is
increasing for $0<x\le N$. Evaluate it at $d_0/2$ and use
$N\le (h+1)d_0/2$ and $e<3$. For $d_0\le1$ there is a single
module type. Alternatively, an ordered encoding of the summands
gives $(h(n+1))^{d_0}$. Put
$$
C=\min\bigl(\log_2(h(n+1)),\,\tfrac12\log_2(3(h+1))\bigr).
$$

Two actions in one ambient linear class with the same specified
$T$-restriction are conjugate by a member of the centralizer of
that restriction. The five-term sequence bounds the dimension
$q$ of $T$-coinvariants on $V$ by $d+j(j-1)/2$. Nakayama's
lemma then bounds the centralizer size by $2^{d_0q}$, and the
trivial full linear group bound is $2^{d_0^2}$. The lifts to an
outer action cost at most $2^{d_0(n-d_0)}$ for fixed
$T$-restriction, and the final extension is uniquely determined
by the outer action and its fixed Sylow restriction.
[Coinvariant and centralizer bound](all_groups_odd_part_at_least_seventeen.md#counting-linear-action-types-with-a-fixed-sylow-restriction) ·
[Outer-action lifts and the final extension](all_group_moderate_odd_part.md#a-fixed-sylow-encoding)

Multiplying and maximizing over $0\le d_0\le n$ gives the
upper exponent
$$
jd+\min\left\{
n(n+C),\
\frac{(n+d+j(j-1)/2+C)^2}{4}
\right\}.
$$
The first choice uses $q\le d_0$. For the second, the variable
part has form $d_0(n+d+j(j-1)/2+C-d_0)$, whose maximum over
the real line is the stated square.

## Integer comparisons

For each $(a,h)$, sum the fixed-Sylow bounds at each rank against the finite rank-specific kernel exponents $U(a,d)$ and the upper counts $C(h,j)$. Also retain the rank-blind and absolute estimates where smaller. Sum these per-order bounds over $a+\lceil\log_2h\rceil\le m$, which is equivalent to $2^a h<2^m$ for odd $h>1$. Upper logarithms use $\operatorname{bitlength}(x^{64})/64$ and exponents are rounded up on a sixteenth-bit grid. The computation uses exact powers to bound the mantissas for each of the sixteen fractional exponents. [Finite kernel method](middle_solvable_shells.md) · [Rank generator](nonsolvable_cofactor_twenty_one_ranks.cpp) · [Exact summation](nonsolvable_small_odd_shells.py)

The lower comparison exponent $L(m)$ is the largest floor base-two logarithm of the five Higman ratios with rank within two of $\lfloor2m/3\rfloor$. Over $65\le m\le102$, the two upper exponents stay below $L(m)$ by at least $8961/16$ and $4587/4$ bits. Both gaps are attained at $m=65$. [Higman’s lower bound](../proof.md#reductions) · [Construction and count](order_4096.md#order-4096) · [Derivation of $J(m)$](../base_and_odd.md#odd-orders-at-every-exponent) · [Li and Qiao, proof of Proposition 14.5](https://arxiv.org/html/2610.14509v3#S14.6)

From this directory, compile the rank generator with a C++17 compiler and pipe its output to the Python computation to display both least gaps.

These commands use [`nonsolvable_small_odd_shells.py`](nonsolvable_small_odd_shells.py).

```sh
c++ -std=c++17 -O3 -I . nonsolvable_cofactor_twenty_one_ranks.cpp -o ./nonsolvable_small_odd_ranks
./nonsolvable_small_odd_ranks 96 | python3 -B nonsolvable_small_odd_shells.py
```
