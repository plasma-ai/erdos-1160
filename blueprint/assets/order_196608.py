"""Bound the order 196608 groups in the m=18 comparison."""

from screen_262144 import kernels
from cohomology_12288 import higman_lower, order_three_actions
from high_rank_65536 import bounds as high_rank_bounds
from main_order_49152 import low_rank_bound
from rank_seven_65536 import bound as rank_seven
from rank_six_65536 import bound as rank_six
from s3_kernel_16384 import bounds as neither_normal_bounds


def kernel_rank_bounds():
    result = high_rank_bounds()
    result.update({d: low_rank_bound(16, d) for d in range(2, 6)})
    result.update({1: 1, 6: rank_six(), 7: rank_seven()})
    assert set(result) == set(range(1, 17))
    return result


def bound():
    normal = sum(value * (2**d + order_three_actions(d))
                 for d, value in kernel_rank_bounds().items())
    return normal + sum(neither_normal_bounds(15).values())


if __name__ == '__main__':
    numerator, denominator = higman_lower(11, 7)
    upper = bound()
    assert upper * denominator < numerator
    print('Order 196608 upper bound', upper)
