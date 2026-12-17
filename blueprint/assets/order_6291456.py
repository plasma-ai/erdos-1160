"""Bound groups of order 3*2^21 by rank and Sylow structure."""

from functools import cache
from math import comb, log2
from unittest.mock import patch

import rank_nine_524288
import rank_ten_524288
from cohomology_12288 import gaussian, higman_lower, order_three_actions
from order_3145728 import kernel_rank_bounds as previous_kernel_counts
from rank_nine_2097152 import bound as rank_nine
from rank_six_65536 import profiles
from ranks_9_to_17_131072 import bounds as high_rank_bounds
from ranks_seven_eight_1048576 import bounds as rank_seven_and_eight
from ranks_seven_eight_1048576 import extension_exponent as near_elementary_exponent
from s3_rank_three import bounds as neither_normal_bounds
from s3_rank_three import extension_exponent as elementary_pencil_exponent


def frattini_order_1024(rank):
    relations = comb(rank + 1, 2)
    rank_nine_524288.branch_bounds.cache_clear()
    try:
        with patch.object(rank_nine_524288, 'RANK', rank):
            previous = rank_nine_524288.bound()
    finally:
        rank_nine_524288.branch_bounds.cache_clear()
    return previous - 2**(10 * relations) + gaussian(relations, 10)


def frattini_order_512(rank):
    caches = (
        rank_ten_524288.involutions,
        rank_ten_524288.lifts,
        rank_ten_524288.lifted_involutions,
        rank_ten_524288.lifted_rank_one,
    )
    for function in caches:
        function.cache_clear()
    try:
        with patch.multiple(rank_ten_524288, D=rank, EXTERIOR=comb(rank, 2),
                            RELATIONS=comb(rank + 1, 2)):
            return rank_ten_524288.bound()
    finally:
        for function in caches:
            function.cache_clear()


def maximum_lift(d):
    return max(
        min(near_elementary_exponent(20, d, k, group_class, first),
            elementary_pencil_exponent(20, d, k, group_class, first))
        for k in range(21 - d)
        for group_class, first in profiles(20, d, k)
    )


@cache
def kernel_rank_bounds():
    previous = previous_kernel_counts()
    ranks = {1: 1}
    for rank in range(2, 7):
        ranks[rank] = previous[rank] * 2**maximum_lift(rank)
    ranks.update(rank_seven_and_eight(21))
    ranks[9] = rank_nine()
    ranks[10] = frattini_order_1024(10) * 2**maximum_lift(10)
    ranks[11] = frattini_order_1024(11)
    ranks[12] = frattini_order_512(12)
    ranks.update(high_rank_bounds(13))
    assert set(ranks) == set(range(1, 22))
    return ranks


@cache
def normal_sylow_bound():
    return sum(
        count * (2**rank + order_three_actions(rank))
        for rank, count in kernel_rank_bounds().items()
    )


@cache
def neither_normal_bound():
    return sum(neither_normal_bounds(20).values())


def bound():
    return normal_sylow_bound() + neither_normal_bound()


if __name__ == '__main__':
    numerator, denominator = higman_lower(15, 8)
    normal = normal_sylow_bound()
    neither = neither_normal_bound()
    total = bound()
    assert normal < 2**674
    assert neither < 2**667
    assert total * denominator < numerator
    print('Normal-Sylow upper bound', normal, log2(normal))
    print('Neither-normal upper bound', neither, log2(neither))
    print('Order 6291456 upper bound', total, log2(total))
