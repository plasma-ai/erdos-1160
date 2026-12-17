# Ranks one through nine at order 201326592

The [integer computation](normal_low_ranks_m28.py) bounds the groups of
order $3\cdot2^{26}$ with a normal Sylow subgroup and with Sylow
2-subgroup of rank at most nine. The subtotal is below $2^{-17}$
times the Higman lower bound for $g(2^{28})$ with parameters $(18,10)$.
Ranks one through eight contribute less than $2^{-47}$ times that
lower bound.

Evaluate the [exponent-27 rank recurrences](normal_low_ranks_m27.md)
at kernel exponent 26. The rank-two through rank-eight counts use the
same central quotient proofs. The rank-nine count also groups the
consecutive lifts of the same class in the elementary lower central
layer case. The subtotal has base-two logarithm $1271.672601486$.

```sh
python3 -B normal_low_ranks_m28.py
```
