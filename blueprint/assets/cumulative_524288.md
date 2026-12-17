# The cumulative group-count comparison at m=19

For the number $g(n)$ of isomorphism classes of groups of order $n$,
$$
\sum_{1\le n<524288}g(n)<g(524288).
$$

The [exact computation](cumulative_524288.py) uses the disjoint-family
argument from the [cumulative comparison through m=17](cumulative_131072.md).
The direct-product injection counts $g(262144)$ groups of order 524288.
The Higman construction at quotient dimension twelve and Frattini
dimension seven gives a disjoint family by excluding central
involutions outside the Frattini subgroup. This family has size at least
$$
218236059145171169105600780950915967985362599134628503176797996707718926174675284800248404245637287532026236.
$$

For orders below 262144, start with the
[exact sum bound at m=18 with order 131072 excluded](cumulative_262144.md).
The unweighted rank counts in the [order 393216 proof](order_393216.md)
bound $g(131072)$. The [m=19 comparison](order_524288.md), including the
sharper bound for order 354294, bounds the sum over all orders strictly
between 262144 and 524288. Adding these three terms gives the bound
$$
\sum_{\substack{1\le n<524288\\n\ne262144}}g(n)
\le
77814620054123626115711395166545546518255366969858002846567170481270379921987704945530735357257217427233571.
$$
This is below the lower bound for the disjoint family.
The direct-product image then supplies the term $g(262144)$.
