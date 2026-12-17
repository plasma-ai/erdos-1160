# Class-three seeds with both commutator layers of width five

For elementary abelianization of rank $d$ and profile $(k,c,f)=(10,3,5)$,
the combined seed count is below $2^{633}$ at $d=12$ and $2^{723}$
at $d=13$. The base-two logarithms are $631.676805$ and $721.688861$,
respectively. The seed count adds the contributions by maximal rank
of an action difference on $E=P'$ with image in $B=\gamma_3(P)$.
[Integer computation](class_three_five_five_m30.py)

Maximal action ranks one and two give no groups. The first is excluded
by the rank-one tensor argument for $\dim B\ge3$. For the second,
the action factors through a common two-dimensional quotient of
$E/B$. Jacobi forces its two commutator forms to have support of
dimension three, and the polarization identity for squares then
contradicts the requirement that the square of any element commutes
with that element. [Rank-one exclusion](class_three_rank_action_m26.md) · [Rank-two exclusion](rank_two_common_kernel_m30.md)

At maximal rank three, normalize a rank-three difference and count
orbits of the doubling map under its stabilizer. At ranks four and
five, keep the earlier count of action images and use the lower
bound $|a-r|$ for the cyclic norm rank, where $a$ is the rank of the
doubling map and $r$ is the maximal action rank. The cyclic splitting
bound then gives the extension weight in the computation. [Rank-three count](rank_three_pivot_m30.md) · [Earlier action count](class_three_rank_action_m26.md)

Run from the directory containing this file.

~~~sh
python3 -B class_three_five_five_m30.py
~~~
