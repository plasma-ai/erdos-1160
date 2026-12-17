"""Check the odd-part-three comparison at exponents 33 through 37."""

from argparse import ArgumentParser
from functools import cache
from math import log2

import normal_inner_high_ranks_m30 as inner
import normal_low_ranks_30_to_52 as low
import normal_middle_ranks_30_to_52 as middle
import normal_rank_thirteen_m30 as next_ranks
from normal_high_ranks_m30 import bounds as small_frattini_bounds
from normal_large_ranks_m34_52 import rank_terms
from ranks_seven_eight_1048576 import higman_parameters
from s3_mod_two_bridge_m30 import bound as neither_normal_bound


@cache
def generated_rank_terms():
    return rank_terms(34, 37)


@cache
def normal_sylow_bounds(m):
    target = m - 2
    if m == 33:
        high = {**inner.bounds(m), **small_frattini_bounds(m)}
    else:
        high = generated_rank_terms()[m].copy()
        if m in (34, 35):
            high[14] = inner.bound(14, target)
    ranks = {
        **low.bounds(m),
        **middle.bounds(m),
        **{rank: next_ranks.bound(rank, target) for rank in (12, 13)},
        **high,
    }
    if set(ranks) != set(range(1, target + 1)):
        raise AssertionError('The normal Sylow calculation must cover every rank')
    return ranks


@cache
def bound(m):
    return sum(normal_sylow_bounds(m).values()) + neither_normal_bound(m)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('first', nargs='?', type=int, default=33)
    parser.add_argument('last', nargs='?', type=int, default=37)
    args = parser.parse_args()
    if not 33 <= args.first <= args.last <= 37:
        parser.error('The comparison exponents must lie from 33 through 37')
    for m in range(args.first, args.last + 1):
        total = bound(m)
        numerator, denominator = higman_parameters(m)
        if 32 * total * denominator >= numerator:
            raise AssertionError(f'The odd-part-three subtotal exceeded its allowance at m={m}')
        print(m, log2(total), total * denominator / numerator, flush=True)


if __name__ == '__main__':
    main()
