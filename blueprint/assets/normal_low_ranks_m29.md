# Ranks one through nine at order 402653184

The [integer computation](normal_low_ranks_m29.py) bounds the groups of
order $3\cdot2^{27}$ with a normal Sylow subgroup and with Sylow
2-subgroup of rank at most nine. The subtotal is below $2^{-23}$
times the Higman lower bound for $g(2^{29})$ with parameters $(19,10)$.
Ranks one through eight contribute less than $2^{-62}$ times that
lower bound.

Evaluate the [exponent-27 rank recurrences](normal_low_ranks_m27.md)
at kernel exponent 27. The rank-two through rank-eight counts use the
same central quotient proofs. The rank-nine count also groups the
consecutive lifts of the same class in the elementary lower central
layer case. The subtotal has base-two logarithm $1418.676322322$.

~~~sh
python3 -B normal_low_ranks_m29.py
~~~
