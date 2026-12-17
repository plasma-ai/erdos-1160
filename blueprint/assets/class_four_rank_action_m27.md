# Class-four seed with elementary abelianization

Let $P$ have order $2^{23}$, rank thirteen, class four, and an
elementary abelianization. Its derived and Frattini subgroups coincide
and have order $2^{10}$. For first commutator rank four or five,
[`class_four_rank_action_m27.py`](class_four_rank_action_m27.py)
counts fewer than $2^{795}$ such groups at each rank.

Use the [rank-twelve class-four counting argument](rank_four_class_four_m26.md)
with rank thirteen. Its four terms count an elementary Frattini
subgroup, a Frattini subgroup of type $C_4\times C_2^8$, other abelian
Frattini subgroups, and nonabelian Frattini subgroups. Within the other
abelian types, specialize the two exponent-eight profile counts from
the [general rank-thirteen seed](normal_rank_thirteen_m26.md).
The profiles for $C_8\times C_2^7$ and $C_8\times C_4\times C_2^5$
give bounds for all extensions by the respective type, so they also
apply in each class-four case. Take their minimum with the previous
counts and retain the other terms.

## Class at least five

The non-elementary terms apply to every class at least four. When the
Frattini subgroup $E$ is elementary and the class is at least five,
choose action differences $M_1,M_2,M_3$ and $v\in E$ such that
$M_1M_2M_3v\ne0$. Such a product exists since $\gamma_5(P)$ is generated
by triple compositions of the differences on $E$. The differences
commute and have square zero. Their eight subproducts on $v$ are
independent. A relation with a smallest subset among its nonzero
coefficients, multiplied by the product indexed by the complementary
subset, leaves just $M_1M_2M_3v$, a contradiction. In particular each
$M_i$ has rank at least four. Use the usual action image basis count
with unitriangular involution counts, allowing maximal rank four or
five only. The corresponding cyclic splitting counts give the bound
`class_five_bound()`, below $2^{794}$.
