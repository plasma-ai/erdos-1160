"""Exact bounds for the odd-part-three orders at exponents 30 through 32."""

from functools import cache
from math import log2

import normal_high_ranks_m30
import normal_inner_high_ranks_m30
import normal_low_ranks_30_to_52
import normal_middle_ranks_30_to_52
import normal_rank_thirteen_m30
from ranks_seven_eight_1048576 import higman_parameters
from s3_mod_two_bridge_m30 import bound as mod_two_neither_normal_bound
from s3_whole_layers import bounds as neither_normal_bounds


@cache
def normal_sylow_bounds(m=30):
    target = m - 2
    result = {
        **normal_low_ranks_30_to_52.bounds(m),
        **normal_middle_ranks_30_to_52.bounds(m),
        **{rank: normal_rank_thirteen_m30.bound(rank, target) for rank in (12, 13)},
        **{rank: normal_inner_high_ranks_m30.bound(rank, target) for rank in range(14, m - 13)},
        **normal_high_ranks_m30.bounds(m),
    }
    if set(result) != set(range(1, target + 1)):
        raise AssertionError('The normal Sylow calculation must cover every rank')
    return result


@cache
def neither_normal_bound(m=30):
    if m >= 32:
        return mod_two_neither_normal_bound(m)
    return sum(neither_normal_bounds(m - 3).values())


@cache
def bound(m=30):
    return sum(normal_sylow_bounds(m).values()) + neither_normal_bound(m)


if __name__ == '__main__':
    for m, allowance in ((30, 1024), (31, 8192), (32, 32)):
        total = bound(m)
        numerator, denominator = higman_parameters(m)
        if allowance * total * denominator >= numerator:
            raise AssertionError(f'The odd-part-three subtotal exceeded its comparison at m={m}')
        print('Comparison exponent', m)
        print('Normal Sylow exponents by rank')
        for rank, count in sorted(normal_sylow_bounds(m).items()):
            print(rank, log2(count))
        print('Neither Sylow normal exponent', log2(neither_normal_bound(m)))
        print('Odd part three subtotal exponent', log2(total))
        print('Fraction of Higman lower bound', total * denominator / numerator)
