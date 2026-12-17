"""Exact bound for the exponent-28 odd-part-three order."""

from functools import cache
from math import log2

import normal_high_rank_m28
import normal_low_ranks_m28
import normal_rank_thirteen_m28
import normal_ranks_fourteen_fifteen_m28
from cohomology_12288 import higman_lower
from s3_whole_layers import bounds as neither_normal_bounds


@cache
def normal_sylow_bounds():
    result = {
        **normal_low_ranks_m28.bounds(),
        **{rank: normal_rank_thirteen_m28.bound(rank) for rank in range(10, 14)},
        **{rank: normal_ranks_fourteen_fifteen_m28.bound(rank) for rank in (14, 15)},
        **normal_high_rank_m28.bounds(),
    }
    if set(result) != set(range(1, 27)):
        raise AssertionError('The normal Sylow calculation must cover ranks one through twenty-six')
    return result


@cache
def neither_normal_bound():
    return sum(neither_normal_bounds(25).values())


@cache
def bound():
    return sum(normal_sylow_bounds().values()) + neither_normal_bound()


if __name__ == '__main__':
    total = bound()
    numerator, denominator = higman_lower(18, 10)
    if 256 * total * denominator >= numerator:
        raise AssertionError('The odd-part-three subtotal exceeded one two hundred fifty-sixth of the comparison')
    print('Normal Sylow exponents by rank')
    for rank, count in sorted(normal_sylow_bounds().items()):
        print(rank, log2(count))
    print('Neither Sylow normal exponent', log2(neither_normal_bound()))
    print('Odd part three subtotal exponent', log2(total))
    print('Fraction of Higman lower bound', total * denominator / numerator)
