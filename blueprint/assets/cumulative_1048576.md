# The cumulative group-count comparison at m=20

For the number $g(n)$ of isomorphism classes of groups of order $n$,
$$
\sum_{1\le n<1048576}g(n)<g(1048576).
$$

The [exact computation](cumulative_1048576.py) uses the
[disjoint-family argument](cumulative_131072.md).
Taking a direct product with $C_2$ injects the groups of order
524288 into the groups of order 1048576. The Higman construction
with quotient dimension thirteen and Frattini dimension seven
counts groups with no central involution outside the Frattini
subgroup. Its lower bound for this disjoint family is
$$
16104944858475323185805550176753747779996083556002442684553577865164624964779670925581609514250935556111686578334115643490239071.
$$

Use the [sum bound at m=19 with order 262144 excluded](cumulative_524288.md)
for the older orders. Add the unweighted rank bounds from the
[order 786432 proof](order_786432.md) for $g(262144)$.
Finally sum the [new bounds](order_1048576.md) over the
orders strictly between 524288 and 1048576. The result is
$$
\sum_{\substack{1\le n<1048576\\n\ne524288}}g(n)
\le
4411291707170282291289446806086675939281772499055276003976397515835697691569241297273686172868257036256161411874263881736536164.
$$
The bound is smaller than the disjoint-family lower bound.
The direct-product image supplies the contribution of $g(524288)$.
