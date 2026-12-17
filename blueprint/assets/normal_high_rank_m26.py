"""Bound ranks fourteen through twenty-four for the order 3*2^24 comparison."""

from functools import cache
from math import comb, log2
from unittest.mock import patch

from cohomology_12288 import gaussian, higman_lower, order_three_actions
from normal_rank_eleven_m25 import improved_seed
from order_12582912 import high_rank_32768, high_rank_tables, shear_orbit_count
from order_6291456 import frattini_order_512


def rank_fifteen_bound():
    rank = 15
    central = gaussian(comb(rank + 1, 2), 9)
    return frattini_order_512(rank) - central + shear_orbit_count(rank, 9)


@cache
def bounds():
    result = {14: improved_seed(14), 15: rank_fifteen_bound()}
    with patch.object(high_rank_tables, 'orbit_count', shear_orbit_count), patch.object(
        high_rank_32768, 'orbit_count', shear_orbit_count,
    ):
        result.update(high_rank_tables.bounds.__wrapped__(16))
    if set(result) != set(range(14, 25)):
        raise AssertionError('The normal-Sylow bounds must cover ranks fourteen through twenty-four')
    return {rank: count * (2**rank + order_three_actions(rank)) for rank, count in result.items()}


if __name__ == '__main__':
    subtotal = sum(bounds().values())
    numerator, denominator = higman_lower(17, 9)
    if 2**20 * subtotal * denominator >= numerator:
        raise AssertionError('The high-rank subtotal exceeded its comparison allowance')
    for rank, count in sorted(bounds().items()):
        print(rank, log2(count))
    print('High-rank subtotal log2', log2(subtotal))
