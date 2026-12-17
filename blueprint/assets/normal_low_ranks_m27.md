# Ranks one through nine at order 100663296

The [integer computation](normal_low_ranks_m27.py) bounds groups of order
$3\cdot2^{25}$ with a normal Sylow subgroup and with Sylow 2-subgroup
of rank at most nine. The subtotal is below $2^{-11}$ times the Higman
lower bound for $g(2^{27})$ with parameters $(17,10)$. Ranks one through
eight contribute less than $2^{-32}$ times that lower bound.

The rank-one Sylow 2-subgroup is cyclic. At ranks two through six,
evaluate the [tensor and radical central-lift recurrence](radical_tensor_32768.md)
at kernel exponent $25$. Evaluate the
[rank-seven and rank-eight bounds](lower_ranks_4194304.md) at the same
exponent. Multiply the kernel count at rank $d$ by the normal Sylow
factor $2^d+|\operatorname{GL}(d,2)|_3$.

For rank nine, evaluate the [grouped central-lift count for exponent
26](normal_rank_nine_m26.md) at kernel exponent $25$ rather than
$24$. The same quotient chain and direct seed counts apply. The extra
lift is included among the possible widths in the elementary-layer
recurrence for the class-four seed. It is included as a central lift
in the remaining branches. The largest contribution comes from the
ordinary seed branch, with base-two logarithm $1132.668125$. The
weighted rank-nine subtotal has logarithm $1132.671856$.

~~~sh
python3 -B normal_low_ranks_m27.py
~~~
