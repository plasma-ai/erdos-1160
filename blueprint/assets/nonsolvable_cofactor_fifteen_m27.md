# Nonsolvable groups of odd part 15 for exponents 25 through 32

The [exact computation](nonsolvable_cofactor_fifteen_m27.py) bounds the
number of nonsolvable groups of order $125829120=15\cdot2^{23}$
by $2^{925}$. It also checks that the cumulative odd-part 15
subtotal below $2^m$ is below $g(2^m)/2^{47}$ for every
$25\le m\le32$.

## Kernel upper bounds

Write $L_{d,w}$ for the Higman lower bound using Frattini rank
$d$ and Frattini subgroup order $2^w$. For a finite 2-group
$P$, adjoining a direct factor $C_3$ preserves its isomorphism
type because $P$ is the unique Sylow 2-subgroup of
$P\times C_3$. Apply the existing bounds for orders of odd
part three to obtain the following upper bounds on $g(2^n)$.

| $n$ | Upper bound | Comparison |
| ---: | ---: | --- |
| 20 | $2^{579}$ | [Order 3145728](order_3145728.md) |
| 21 | $L_{15,8}$ | [Order 6291456](order_6291456.md) |
| 22 | $2^{770}$ | [Order 12582912](order_12582912.md) |
| 23 | $L_{16,9}/8$ | [Exponent 25](cofactor_three_m25.md) |
| 24 | $L_{17,9}/128$ | [Exponent 26](cofactor_three_m26.md) |

For $n<20$, adjoining $C_2^{20-n}$ and using direct product
cancellation gives $g(2^n)\le g(2^{20})$. Starting at exponent 24,
take the smaller of the table bound and the
[elementary fixed-rank bound](odd_order_comparison.md#a-bound-by-frattini-rank-for-prime-powers)
$2^{nd(n-d)/2}$ at each rank $d$.

For $n=25,26$, let $C$ be a central subgroup of order two in the
kernel group $P$ of Frattini rank $d$. If $C\le\Phi(P)$, then
$P/C$ has rank $d$. Its central extensions by $C$ are described
by values on at most $d(2n-1-d)/2$ relators on a minimal
generating set of $P/C$. If $C$ lies outside $\Phi(P)$, there
is a maximal subgroup avoiding $C$. Centrality gives
$P\cong C_2\times(P/C)$ and the quotient has rank $d-1$.
If $K(n,d)$ counts the isomorphism types at rank $d$,
the two cases give
$$
K(n,d)\le
2^{d(2n-1-d)/2}K(n-1,d)+K(n-1,d-1).
$$
Use the smaller of this expression and the elementary
fixed-rank bound. There is one cyclic group and one
elementary abelian group, which cover the endpoint ranks.
[Rank presentation bound](radical_large_odd_part.md#extensions-over-a-fixed-quotient-by-the-solvable-radical)

## Extension weights

The only quotients by the normal 2-core are $A_5$ and $S_5$.
The [marked presentation bounds](nonsolvable_cofactor_fifteen.md)
over a kernel of order $2^n$ and rank $d$ have weight at most
$$
8|\operatorname{GL}(d,2)|_5\,
2^{d(n-d)+d(d-1)/2+cn},
$$
where $c=1$ for $A_5$ and $c=3$ for $S_5$. This is at most
$2^{n^2/2+(c+1/4)n+3}$ by the same proof. Use the last
bound with the kernel count up to $n=24$ and the first
bound summed over ranks for $n=25,26$.

Since $|A_5|=60$ and $|S_5|=120$, the cumulative sum below
$2^m$ uses kernel exponents through $m-6$ and $m-7$ respectively.
At order $125829120$ the two kernel exponents are 21 and 20.
The computation adds the weight bounds as integers and compares
the cumulative sum with the exact Higman construction. Its
smallest logarithmic gap is greater than 47 bits, at $m=32$.

~~~sh
python3 -B nonsolvable_cofactor_fifteen_m27.py
~~~
