"""Bound the rank-one through rank-eight 2-groups of order 131072."""

from order_196608 import kernel_rank_bounds
from radical_tensor_32768 import extension_exponent
from rank_six_65536 import profiles


def bounds():
    quotient_order_exponent = 16
    previous = kernel_rank_bounds()
    result = {1: 1}
    maxima = []
    for rank in range(2, 9):
        exponent = max(
            extension_exponent(quotient_order_exponent, rank, k, group_class, first)
            for k in range(quotient_order_exponent - rank + 1)
            for group_class, first in profiles(quotient_order_exponent, rank, k)
        )
        maxima.append(exponent)
        result[rank] = previous[rank] * 2**exponent
    assert maxima == [17, 31, 42, 51, 59, 66, 72]
    return result
