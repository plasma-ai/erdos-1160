# Groups of order 15925248

Burnside's theorem makes all groups of order $15925248=243\cdot2^{16}$
solvable. Apply the [proper-divisor recurrence](cofactor_243_m22.md)
with the [bounds from the preceding comparison](screen_16777216.py).
At each proper divisor take the least of the available bounds from the
preceding comparison, the elementary abelian extension bound, and either
the prime-power rank bounds or the recursive sum over minimal normal
subgroups. The largest possible proper quotient is $7962624$, so every
quotient is within the preceding comparison's range.

At the top order, applying the extension recurrence gives the largest
term for an elementary abelian 2-kernel of rank two, with quotient order
$3981312$. Its upper exponent is 767.8070305121423. The combined upper
exponent is 768.4027299636311. The [integer computation](cofactor_243_m24.py)
verifies $g(15925248)<2^{769}$ and checks that 512 times the integer upper
bound is below the Higman lower bound for $g(2^{24})$ with parameters
$(15,9)$.
