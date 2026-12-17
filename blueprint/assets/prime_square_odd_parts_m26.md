# The groups of orders $25\cdot 2^{21}$ and $49\cdot 2^{20}$

The [exact calculation](prime_square_odd_parts_m26.py) uses the
prime-square odd-part proof from the $m=25$ comparison with Sylow
2-exponents increased by one. The proof applies to all groups of
these orders by Burnside's $p^aq^b$ theorem. The odd Fitting group
in the quotient by $O_2(G)$ has order $p^2$, with the same possible
types and the same Sylow 2-actions on the character group. Only the
kernel sizes and the possible character multiplicities change.

The rank-indexed kernel bounds now extend through exponent 21.
The computation proves that the combined count is below $2^{742}$,
with the contribution from odd part 49 below $2^{632}$.

```sh
python3 -B prime_square_odd_parts_m26.py
```
