# Absolute bounds for odd parts five, seven, eleven and thirteen

For every $43\le m\le64$, groups of orders below $2^m$ with odd parts
$5,7,11$ or $13$ together number less than $2^{J(m)}/1024$, where
$J(m)=2m^3/27-4m^2/9+2m/9-2$ is the Higman lower exponent.

Use the [action bounds for the four prime odd parts](small_prime_cofactors_cutoff_63.md)
at every kernel exponent $n$. At Frattini rank $d$ and width $w=n-d$,
the combined multipliers for normal Sylow cases, neither-normal
cases with quotient Sylow subgroup of order two, and neither-normal
cases with quotient Sylow subgroup of order four are at most
$2^{2d+3}$, $2^{d^2/2+dw+15}$ and $2^{3d^2/4+dw+14}$ respectively.
Their respective minimum comparison exponents are $n+3$, $n+4$
and $n+5$. These include both possible normal Sylow cases for each
prime, four quotient labels of order two and two of order four.

The [exact computation](prime_odd_four_bridge.py) uses the common finite
rank table, rounds each rank exponent and multiplier exponent
upward, and adds the resulting integer bounds. It compares the
sum to $2^{\lfloor J(m)\rfloor}/1024$.

```sh
python3 -B prime_odd_four_bridge.py
```
