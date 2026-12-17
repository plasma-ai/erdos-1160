# The comparison at order $243\cdot2^{13}$

Let $g(n)$ count groups of order $n$ up to isomorphism. Then
$$
g(243\cdot2^{13})<2^{492}<g(2^{21}).
$$

Every group of order $n=243\cdot2^{13}$ is solvable by Burnside's
$p^aq^b$ theorem. Use the elementary abelian minimal normal subgroup
count in [`minimal_normal_65536.md`](minimal_normal_65536.md).
For each possible minimal normal subgroup $C_p^r$, multiply an upper
bound for the number of solvable quotients of order $q=n/p^r$ by the
extension factor `extension_factor(q, p, r)`. Sum over every pair
$(p,r)$.

For $(p,r)=(3,4)$ the quotient has order $24576$. Use its established
bound from [`order_comparison_32768.py`](order_comparison_32768.py),
given by `largest_order_bound()`. Its integer value is
$$
34518752534790295323993442027888724716089057226.
$$
The extension factor for this pair is
$$
326516669120110549097043116906375318171811840.
$$
Every other quotient uses the generic bound in [`minimal_normal_65536.py`](minimal_normal_65536.py).

The adjacent integer computation verifies that the sum is below $2^{492}$
and below the Higman lower bound `higman_lower(13, 8)` for $g(2^{21})$.
The base-two logarithms of the computed sum and Higman lower bound are
approximately $491.991002$ and $498.578018$, respectively.

From the directory containing this file, run

These commands use [`cofactor_243_minimal_normal.py`](cofactor_243_minimal_normal.py).

```sh
PYTHONDONTWRITEBYTECODE=1 \
  python3 cofactor_243_minimal_normal.py
```
