"""Bound groups of order 3*2^19 by the Sylow kernels."""

from functools import cache
from math import log2

from cohomology_12288 import higman_lower, order_three_actions
from lower_ranks_524288 import bounds as ranks_seven_and_eight
from order_786432 import kernel_rank_bounds as previous_kernel_counts
from radical_tensor_32768 import extension_exponent
from rank_nine_524288 import bound as rank_nine
from rank_six_65536 import profiles
from rank_ten_524288 import bound as rank_ten
from ranks_9_to_17_131072 import bounds as high_rank_bounds
from s3_kernel_262144 import bounds as neither_normal_bounds


@cache
def kernel_rank_bounds():
    previous = previous_kernel_counts()
    ranks = {1: 1}
    maxima = []
    for rank in range(2, 7):
        exponent = max(
            extension_exponent(18, rank, k, group_class, first)
            for k in range(19 - rank)
            for group_class, first in profiles(18, rank, k)
        )
        maxima.append(exponent)
        ranks[rank] = previous[rank] * 2**exponent
    assert maxima == [19, 35, 48, 59, 69]

    ranks.update(ranks_seven_and_eight())
    ranks[9] = rank_nine()
    ranks[10] = rank_ten()
    ranks.update(high_rank_bounds(11))
    assert set(ranks) == set(range(1, 20))
    return ranks


@cache
def normal_sylow_bound():
    return sum(
        count * (2**rank + order_three_actions(rank))
        for rank, count in kernel_rank_bounds().items()
    )


@cache
def neither_normal_bound():
    return sum(neither_normal_bounds(18).values())


def bound():
    return normal_sylow_bound() + neither_normal_bound()


if __name__ == '__main__':
    numerator, denominator = higman_lower(13, 8)
    normal = normal_sylow_bound()
    neither = neither_normal_bound()
    upper = bound()
    assert normal < 2**494
    assert neither < 2**483
    assert upper < 2**494
    assert upper * denominator < numerator
    print('Normal-Sylow upper bound', normal, log2(normal))
    print('Neither-normal upper bound', neither, log2(neither))
    print('Order 1572864 upper bound', upper, log2(upper))
