# Ranks twelve and thirteen at exponents 30 through 35

For each $30\le m\le35$, the rank-twelve and rank-thirteen kernels with
a normal Sylow subgroup contribute together less than $1/256$ of the
Higman lower bound for $g(2^m)$. The integer computation uses the Higman
parameters $d_0=\lfloor(2m-1)/3\rfloor$ and $m-d_0$.
[Exact computation](normal_rank_thirteen_m30.py)

| $m$ | Rank 12 upper log base two | Rank 13 upper log base two | Combined share of the Higman lower bound |
| --- | ---: | ---: | ---: |
| 30 | 1590.675329 | 1593.479694 | 0.0000040591 |
| 31 | 1768.456233 | 1774.545759 | 0.0000037717 |
| 32 | 1954.199301 | 1970.335936 | 0.0002056997 |
| 33 | 2148.689827 | 2180.734180 | 0.0010840892 |
| 34 | 2352.290551 | 2402.263314 | 0.0015644082 |
| 35 | 2566.020294 | 2634.225278 | 0.0030474056 |

The target kernel order is $2^{m-2}$, and rank $d$ carries normal
Sylow weight $2^d+|\operatorname{GL}(d,2)|_3$. Use the preceding
recurrence with base order $2^{d+10}$, counting the largest class-three
quotient at or above base order directly when its abelianization excess
is zero or one. For elementary abelianization, the wider third layers
use the exact rank-pivot neighborhood and strengthened norm bounds. The
two width-five layers also use a direct maximal-rank-three count.
[Previous recurrence](normal_rank_thirteen_m29.md) · [Class-three action bounds](class_three_action_m30.md) · [Two width-five layers](class_three_five_five_m30.md)

The class-four base profile with derived order $2^{10}$ and first
commutator rank five uses a refinement of the Frattini-1024 seed count.
At abelianization excess at least two, use the smaller of the single
central lift count and the grouped continuation count. The latter
divides by all automorphisms of each possible abelian kernel. In the
class-three and class-four seeds of derived order $2^8$, first
commutator rank two, and excess two, split the counts by whether the
first layer is elementary. When it is elementary, so are all its
subsequent derived layers. The projected rank-two cohomology bound then
holds throughout the lift recurrence.
[Class-four seed](class_four_first_five_m30.md) · [Full kernel automorphism counts](full_kernel_lifts_m30.md)

Run from the directory containing this file.

~~~sh
python3 -B normal_rank_thirteen_m30.py
~~~
