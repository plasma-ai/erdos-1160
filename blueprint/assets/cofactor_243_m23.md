# Groups of order 7962624

Burnside's theorem makes every group of order $7962624=243\cdot2^{15}$
solvable. Apply the [previous divisor recurrence](cofactor_243_m22.md)
with the [new smaller-quotient estimates](screen_8388608.py). For each
proper divisor, use the smallest available bound among the earlier
comparison, the elementary abelian extension bound, the prime-power
rank bound where applicable, and the recursive sum over minimal normal
subgroups. Every quotient at the top order is below $2^{22}$.

The [integer computation](cofactor_243_m23.py) gives an upper exponent
of 645.1222230475263, so $g(7962624)<2^{646}$. Integer cross
multiplication verifies that sixteen times the exact upper bound
is below the Higman lower bound on $g(2^{23})$.

~~~sh
  python3 -B cofactor_243_m23.py
~~~
