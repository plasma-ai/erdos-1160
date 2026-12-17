# Cumulative solvable counts with odd parts nine and fifteen

Write $T_m=g(2^m)-g(2^{m-1})$, where $g(u)$ counts isomorphism
classes of groups of order $u$. For each exponent $28\le m\le64$,
the combined count of solvable groups of even order below $2^m$
with odd part nine or fifteen is less than $T_m/2^{17}$. A Sylow
2-subgroup of each group has order $2^a$ with $1\le a\le m-4$.
The [program](cofactors_9_15_middle_coset.py) evaluates the sum
with the [Sylow coset upper bound](cofactors_9_15_m28.md) at every
such $a$.

For ranks at exponents through 25, the calculation uses the
established finite tables from the prime odd-part comparison.
At exponent 26, divide the rank counts in
[the normal Sylow calculation](cofactor_three_m28.md) by the
action allowances used in that calculation. This extracts the
unweighted 2-group bounds. From exponent 27 onward, regenerate
the rank-indexed counts with the ordinary-depth rank verifier.

When the Sylow 2-subgroup $T$ of the coset image is a Klein
four-group, its two chosen generators act on the odd-fixed block
of $P/\Phi(P)$ as a pair of commuting involutions. The quotient
relators evaluate to inner automorphisms on the kernel $P$, and
these act trivially on its Frattini quotient. Replace the product
of the two fixed-block counts by the smaller
[joint linear action bound](klein_four_linear_actions.md).
The dimensions of the moving character blocks and the numbers of
automorphism and relation lifts are unchanged.

Choose the Frattini dimensions that maximize the Higman lower bound
at $2^m$. At those dimensions, count the
[Higman family disjoint from the direct-product image](cumulative_131072.md#reserving-a-disjoint-family-of-groups).
This gives an explicit lower bound on $T_m$. The computation compares
$2^{17}$ times the cumulative upper count with this lower bound by
cross multiplication.

Run the exact comparison from the directory containing this file.

```sh
python3 -B cofactors_9_15_middle_coset.py
```
