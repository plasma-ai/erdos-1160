# Frattini rank eight at order 262144

Let $g_8(262144)$ count isomorphism classes of groups of order $2^{18}$
and Frattini rank eight. The [integer computation](rank_eight_262144.py) proves
$$
g_8(262144)\le
434856903430337393192969684635897124817203106337925215901857196953546598202990807740688800426250767156430141862472318976.
$$
Their contribution to the normal Sylow group count at order $786432$
is bounded by $499g_8(262144)<2^{407}$, using the
[normal Sylow action count](order_98304.md).

The Frattini subgroup $E$ of such a group has order 1024 and elementary
abelian quotient of rank eight. The bound adds the contributions from
three cases.

| Case | Upper bound, rounded up to a power of two |
| --- | ---: |
| [Abelian $E$](abelian_262144.md) | $2^{397}$ |
| [Nonabelian $E$ with center of order 128 or 256](rank8_high_centers.md) | $2^{389}$ |
| [Nonabelian $E$ with center of order at most 64](rank8_small_centers.md) | $2^{397}$ |

A nonabelian $E$ has noncyclic central quotient, so its center has
order at most 256. For each fixed type of $E$, count outer actions by
their elementary abelian images up to changing the basis of the
quotient. The induced action on the center bounds the group count
through degree-two cohomology.
[Outer actions and extensions](rank_seven_65536.md)
