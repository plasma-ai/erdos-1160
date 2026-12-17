# Frattini ranks eight through sixteen at order 65536

Let $g_d(65536)$ count groups of order $65536$ with Frattini rank $d$. The [integer computation](high_rank_65536.py) verifies

$$
\sum_{d=8}^{16}g_d(65536)\bigl(2^d+|\mathrm{GL}(d,2)|_3\bigr)
\le
176847386506874751030581992979695409587788848009398217400474128758667026413577030773456
<2^{287}.
$$

This is their combined contribution to the two normal Sylow cases at order $3\cdot 65536$.

## Frattini subgroup of order 256 at rank eight

The [rank-seven proof at order 32768](rank_seven_32768.md) bounds groups with the same Frattini subgroup order, using $V=P/\Phi(P)=C_2^7$. Replace $V$ by $C_2^8$. The automorphism and involution bounds depend only on the Frattini subgroup $E$. They therefore apply unchanged. Replace 21 by 28 and 28 by 36 in the respective degree-two estimates, and increase the rank cap of every elementary abelian action image and subgroup of the center-fixing kernel to eight. The latter cap is $8-s$ for the lift of a rank-$s$ projected subgroup.

For abelian $E$, an action element with image of $\tau-1$ of size at least eight gives cohomology exponent at most $5\cdot28+2\cdot8$ for $E=C_2^8$, at most $5\cdot28+3\cdot8$ for $E=C_4\times C_2^6$, and at most $5\cdot28+4\cdot8$ for a rank-six type. For lower ranks $e$ the exponent is at most $5\cdot28+8e$. These use the fixed subgroup order, the respective norm lower bounds, and the bound $e$ on cyclic cohomology ranks. For the remaining actions use the restricted involution counts and the same split according to the size of the norm image. The estimate when some element has both images of size at least four is $6\cdot28+4\cdot8$. Rank-one and negation cases use the same subgroup caps and stabilizer bounds. The elementary central case uses the shear and permutation Burnside count at $(d,w)=(8,8)$. [Order-256 involution checker](abelian_involutions_256.cpp) · [Burnside proof](corank_four_bounds.md)

For nonabelian $E$, keep all the center splits used for rank seven. For a non-elementary center of order 32 the exponents are $4\cdot28+3\cdot8$ when some action element is outside the identity and negation pair, and $4\cdot36$ otherwise. For an elementary center of order 32 they are $3\cdot28+8$ when some difference has rank at least two, $5\cdot36$ for a trivial center action, and $4\cdot28+3\cdot8$ for other actions. For centers of order 64, the cohomology estimate when both images are large is $4\cdot28+2\cdot8$. The other exponents are $36e$ for the trivial and negation center actions, $5\cdot28+8\min(e,4)$ for rank-one differences, and $4\cdot28+8\min(e,3)$ if a large difference occurs without a large norm for the same element. This last exponent is replaced by the maximum with $36e$ if negation can have a large difference, which requires $e\le4$. Projected action images are lifted with the same center-fixing kernel bounds and the new rank cap. The maximum per nonabelian type is multiplied by 56070.

## Ranks nine through sixteen

For ranks nine through thirteen the Frattini subgroup has order $2^w$, with $w=16-d$ from seven down to three. The abelian and nonabelian bounds of the [high-rank order-32768 proof](high_rank_32768.md) apply for these values of $d,w$. The computation evaluates their cohomology estimates and elementary action ranks for the new quotient $C_2^d$, and runs the same Burnside count at the new $(d,w)$.

At rank 14 the Frattini subgroup has order four. It contains a central subgroup of order two by conjugation orbit counting. Its quotient $Q$ has order $2^{15}$ and Frattini subgroup $C_2$. Normalize the alternating commutator form by its rank, which gives at most eight choices. The square values of fourteen generators give at most $2^{14}$ choices per form, so there are at most $2^{17}$ groups $Q$. Each has a presentation on fourteen generators with at most 119 relators. Start with one additional generator for the central involution, include its square and the fourteen centrality relators, and use one of the specified square or commutator values to eliminate it. This leaves at most $\binom{15}2+14=119$ relators. In a central extension of $Q$ by $C_2$, each relator has at most two values on fixed generator lifts. This bounds the rank-14 contribution before weighting by $2^{17+119}=2^{136}$. [Central extension presentation](order_8192.md)

At rank 15 the Frattini subgroup has order two. The same normalization gives at most eight alternating form ranks and $2^{15}$ square data choices, so the count is at most $2^{18}$. At rank 16 the group is elementary abelian and the count is one.
