"""Bound the new odd-part-three order in the exponent-25 comparison."""

from functools import cache
from math import log2

import normal_high_rank_m25
import normal_rank_eleven_m25
import normal_rank_ten_m25
from cohomology_12288 import higman_lower, order_three_actions
from lower_ranks_4194304 import rank_seven_and_eight
from radical_tensor_32768 import rank_bound
from rank_nine_abelian_seed import bound as rank_nine_bound
from rank_six_65536 import profiles
from s3_whole_layers import bounds as neither_normal_bounds


def sylow_weight(rank):
    return 2**rank + order_three_actions(rank)


def maximum_lift(rank):
    return max(
        normal_rank_ten_m25.extension_exponent(22, rank, derived, group_class, first)
        for derived in range(23 - rank)
        for group_class, first in profiles(22, rank, derived)
    )


@cache
def normal_sylow_bounds():
    low_rank_seeds = {rank: rank_bound(22, rank) for rank in range(2, 7)}
    low_rank_seeds.update(rank_seven_and_eight(22))
    low_rank_bounds = {
        rank: seed * 2**maximum_lift(rank) * sylow_weight(rank)
        for rank, seed in low_rank_seeds.items()
    }
    result = {
        1: sylow_weight(1),
        **low_rank_bounds,
        9: rank_nine_bound(23) * sylow_weight(9),
        10: normal_rank_ten_m25.bound(),
        11: normal_rank_eleven_m25.bound(),
        12: normal_rank_eleven_m25.improved_seed(12) * 2**maximum_lift(12) * sylow_weight(12),
        **normal_high_rank_m25.bounds(),
    }
    if set(result) != set(range(1, 24)):
        raise AssertionError('The normal Sylow calculation must cover ranks one through twenty-three')
    return result


@cache
def neither_normal_bound():
    return sum(neither_normal_bounds(22).values())


@cache
def bound():
    return sum(normal_sylow_bounds().values()) + neither_normal_bound()


if __name__ == '__main__':
    total = bound()
    numerator, denominator = higman_lower(16, 9)
    if 8 * total * denominator >= numerator:
        raise AssertionError('The odd-part-three subtotal exceeded one eighth of the comparison')
    print('Normal Sylow exponents by rank')
    for rank, count in sorted(normal_sylow_bounds().items()):
        print(rank, log2(count))
    print('Neither Sylow normal exponent', log2(neither_normal_bound()))
    print('Odd part three subtotal exponent', log2(total))
    print('Fraction of Higman lower bound', total * denominator / numerator)
