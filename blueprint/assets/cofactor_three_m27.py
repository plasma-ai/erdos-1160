"""Exact bound for the exponent-27 odd-part-three order."""

from functools import cache
from math import log2

import normal_high_rank_m27
import normal_low_ranks_m27
import normal_middle_ranks_m27
import normal_rank_fourteen_m27
import normal_rank_thirteen_m27
from cohomology_12288 import higman_lower
from s3_whole_layers import bounds as neither_normal_bounds


@cache
def normal_sylow_bounds():
    result = {
        **normal_low_ranks_m27.bounds(),
        10: normal_middle_ranks_m27.bound(10),
        11: normal_middle_ranks_m27.bound(11),
        12: normal_rank_thirteen_m27.bound(12),
        13: normal_rank_thirteen_m27.bound(13),
        14: normal_rank_fourteen_m27.bound(),
        **normal_high_rank_m27.bounds(),
    }
    if set(result) != set(range(1, 26)):
        raise AssertionError('The normal Sylow calculation must cover ranks one through twenty-five')
    return result


@cache
def neither_normal_bound():
    return sum(neither_normal_bounds(24).values())


@cache
def bound():
    return sum(normal_sylow_bounds().values()) + neither_normal_bound()


if __name__ == '__main__':
    total = bound()
    numerator, denominator = higman_lower(17, 10)
    if 32 * total * denominator >= numerator:
        raise AssertionError('The odd-part-three subtotal exceeded one thirty-second of the comparison')
    print('Normal Sylow exponents by rank')
    for rank, count in sorted(normal_sylow_bounds().items()):
        print(rank, log2(count))
    print('Neither Sylow normal exponent', log2(neither_normal_bound()))
    print('Odd part three subtotal exponent', log2(total))
    print('Fraction of Higman lower bound', total * denominator / numerator)
