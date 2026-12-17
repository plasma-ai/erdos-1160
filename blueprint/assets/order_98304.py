"""Check the exceptional order 98304 in the m=17 comparison."""

from cohomology_12288 import higman_lower, order_three_actions
from high_rank_32768 import bounds as high_rank_bounds
from main_order_49152 import low_rank_bound
from radical_tensor_32768 import rank_bound as rank_with_radical
from rank_seven_32768 import bound as rank_seven
from s3_kernel_16384 import bounds as neither_normal_bounds
from tensor_kernel_bounds import kernel_bound


def normal_sylow_bound():
    ranks = high_rank_bounds()
    ranks[6] = rank_with_radical(15, 6)
    ranks[7] = rank_seven()
    return sum(
        (ranks[d] if d in ranks else
         low_rank_bound(15, d) if 2 <= d <= 5 else kernel_bound(15, d))
        * (2**d + order_three_actions(d))
        for d in range(1, 16)
    )


def bound():
    return normal_sylow_bound() + sum(neither_normal_bounds(14).values())


if __name__ == '__main__':
    numerator, denominator = higman_lower(11, 6)
    value = bound()
    assert value * denominator < numerator
    print('Order 98304 upper bound', value)
