"""Exact bound for the exponent-29 odd-part-three order."""

from functools import cache
from math import log2

import normal_high_rank_m29
import normal_low_ranks_m29
import normal_middle_ranks_m29
import normal_rank_thirteen_m29
import normal_ranks_fourteen_fifteen_m29
from cohomology_12288 import higman_lower
from s3_whole_layers import bounds as neither_normal_bounds


@cache
def normal_sylow_bounds():
    result = {
        **normal_low_ranks_m29.bounds(),
        **normal_middle_ranks_m29.bounds(),
        **{rank: normal_rank_thirteen_m29.bound(rank) for rank in (12, 13)},
        **{rank: normal_ranks_fourteen_fifteen_m29.bound(rank) for rank in (14, 15)},
        **normal_high_rank_m29.bounds(),
    }
    if set(result) != set(range(1, 28)):
        raise AssertionError('The normal Sylow calculation must cover ranks one through twenty-seven')
    return result


@cache
def neither_normal_bound():
    return sum(neither_normal_bounds(26).values())


@cache
def bound():
    return sum(normal_sylow_bounds().values()) + neither_normal_bound()


if __name__ == '__main__':
    total = bound()
    numerator, denominator = higman_lower(19, 10)
    if 128 * total * denominator >= numerator:
        raise AssertionError('The odd-part-three subtotal exceeded one hundred twenty-eighth of the comparison')
    print('Normal Sylow exponents by rank')
    for rank, count in sorted(normal_sylow_bounds().items()):
        print(rank, log2(count))
    print('Neither Sylow normal exponent', log2(neither_normal_bound()))
    print('Odd part three subtotal exponent', log2(total))
    print('Fraction of Higman lower bound', total * denominator / numerator)
