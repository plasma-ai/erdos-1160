"""Bound ranks one through nine in the exponent-27 normal Sylow comparison."""

from functools import cache
from math import log2
from unittest.mock import patch

import normal_rank_nine_m26
from cohomology_12288 import higman_lower, order_three_actions
from lower_ranks_4194304 import rank_seven_and_eight
from radical_tensor_32768 import rank_bound


TARGET = 25


@cache
def bounds():
    kernels = {1: 1, **{rank: rank_bound(TARGET, rank) for rank in range(2, 7)}}
    kernels.update(rank_seven_and_eight(TARGET))
    normal_rank_nine_m26.branch_bounds.cache_clear()
    try:
        with patch.object(normal_rank_nine_m26, 'TARGET', TARGET):
            rank_nine = normal_rank_nine_m26.bound()
    finally:
        normal_rank_nine_m26.branch_bounds.cache_clear()
    return {
        **{rank: count * (2**rank + order_three_actions(rank)) for rank, count in kernels.items()},
        9: rank_nine,
    }


def bound():
    return sum(bounds().values())


if __name__ == '__main__':
    total = bound()
    numerator, denominator = higman_lower(17, 10)
    if set(bounds()) != set(range(1, 10)):
        raise AssertionError('The rank bounds must cover exactly ranks one through nine')
    if 2**11 * total * denominator >= numerator:
        raise AssertionError('The low-rank subtotal exceeded its comparison allowance')
    if 2**32 * (total - bounds()[9]) * denominator >= numerator:
        raise AssertionError('The rank-one-through-eight subtotal exceeded its comparison allowance')
    for rank, count in sorted(bounds().items()):
        print(rank, log2(count))
    print('Low-rank subtotal exponent', log2(total))
    print('Fraction of Higman lower bound', total * denominator / numerator)
