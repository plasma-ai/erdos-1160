"""Count groups of order 3*2^20 using rank-specific Sylow kernel bounds."""

from functools import cache
from math import comb, log2
from unittest.mock import patch

import rank_nine_524288
import rank_ten_524288
from cohomology_12288 import higman_lower, order_three_actions
from order_1572864 import kernel_rank_bounds as previous_kernel_counts
from rank_six_65536 import profiles
from ranks_9_to_17_131072 import bounds as high_rank_bounds
from ranks_seven_eight_1048576 import bounds as ranks_seven_and_eight
from s3_rank_three import bounds as neither_normal_bounds, extension_exponent


def rank_ten_kernel():
    rank_nine_524288.branch_bounds.cache_clear()
    try:
        with patch.object(rank_nine_524288, 'RANK', 10):
            return rank_nine_524288.bound()
    finally:
        rank_nine_524288.branch_bounds.cache_clear()


def rank_eleven_kernel():
    caches = (
        rank_ten_524288.involutions,
        rank_ten_524288.lifts,
        rank_ten_524288.lifted_involutions,
        rank_ten_524288.lifted_rank_one,
    )
    for function in caches:
        function.cache_clear()
    try:
        with patch.multiple(rank_ten_524288, D=11, EXTERIOR=comb(11, 2), RELATIONS=comb(12, 2)):
            return rank_ten_524288.bound()
    finally:
        for function in caches:
            function.cache_clear()


@cache
def kernel_rank_bounds():
    previous = previous_kernel_counts()
    ranks = {1: 1}
    for rank in (2, 3, 4, 5, 6, 9):
        exponent = max(
            extension_exponent(19, rank, k, group_class, first)
            for k in range(20 - rank)
            for group_class, first in profiles(19, rank, k)
        )
        ranks[rank] = previous[rank] * 2**exponent
    ranks.update(ranks_seven_and_eight(20))
    ranks[10] = rank_ten_kernel()
    ranks[11] = rank_eleven_kernel()
    ranks.update(high_rank_bounds(12))
    assert set(ranks) == set(range(1, 21))
    return ranks


@cache
def normal_sylow_bound():
    return sum(
        count * (2**rank + order_three_actions(rank))
        for rank, count in kernel_rank_bounds().items()
    )


@cache
def neither_normal_bound():
    return sum(neither_normal_bounds(19).values())


def bound():
    return normal_sylow_bound() + neither_normal_bound()


if __name__ == '__main__':
    numerator, denominator = higman_lower(14, 8)
    normal = normal_sylow_bound()
    neither = neither_normal_bound()
    total = bound()
    assert normal < 2**579
    assert neither < 2**568
    assert total < 2**579
    assert 16 * total * denominator < numerator
    print('Normal-Sylow upper bound', normal, log2(normal))
    print('Neither-normal upper bound', neither, log2(neither))
    print('Order 3145728 upper bound', total, log2(total))
