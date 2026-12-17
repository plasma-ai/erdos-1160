"""Exact bound for the exponent-26 odd-part-three order."""

from functools import cache
from math import log2

import normal_high_rank_m26
import normal_middle_ranks_m26
import normal_rank_nine_m26
import normal_rank_thirteen_m26
import normal_rank_twelve_m26
from cofactor_three_m25 import normal_sylow_bounds as previous_bounds
from cohomology_12288 import higman_lower
from normal_rank_ten_m25 import extension_exponent
from rank_six_65536 import profiles
from s3_whole_layers import bounds as neither_normal_bounds


def low_rank_lift(rank):
    return max(
        extension_exponent(23, rank, derived, group_class, first)
        for derived in range(24 - rank)
        for group_class, first in profiles(23, rank, derived)
    )


@cache
def normal_sylow_bounds():
    low_ranks = {rank: previous_bounds()[rank] * 2**low_rank_lift(rank) for rank in range(2, 9)}
    result = {
        1: previous_bounds()[1],
        **low_ranks,
        9: normal_rank_nine_m26.bound(),
        10: normal_middle_ranks_m26.bound(10),
        11: normal_middle_ranks_m26.bound(11),
        12: normal_rank_twelve_m26.bound(),
        13: normal_rank_thirteen_m26.bound(),
        **normal_high_rank_m26.bounds(),
    }
    if set(result) != set(range(1, 25)):
        raise AssertionError('The normal Sylow calculation must cover ranks one through twenty-four')
    return result


@cache
def neither_normal_bound():
    return sum(neither_normal_bounds(23).values())


@cache
def bound():
    return sum(normal_sylow_bounds().values()) + neither_normal_bound()


if __name__ == '__main__':
    total = bound()
    numerator, denominator = higman_lower(17, 9)
    if 128 * total * denominator >= numerator:
        raise AssertionError('The odd-part-three subtotal exceeded one hundred twenty-eighth of the comparison')
    print('Normal Sylow exponents by rank')
    for rank, count in sorted(normal_sylow_bounds().items()):
        print(rank, log2(count))
    print('Neither Sylow normal exponent', log2(neither_normal_bound()))
    print('Odd part three subtotal exponent', log2(total))
    print('Fraction of Higman lower bound', total * denominator / numerator)
