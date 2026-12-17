"""Bound normal Sylow ranks 15 through 25 for groups of order 3*2^25."""

from functools import cache
from math import comb, log2
from unittest.mock import patch

from cohomology_12288 import gaussian, higman_lower, order_three_actions
from normal_rank_thirteen_m26 import refined_seed
from order_12582912 import high_rank_32768, high_rank_tables, shear_orbit_count
from order_6291456 import frattini_order_512


def shear_replacement(rank, corank):
    relation_dimension = comb(rank + 1, 2)
    return shear_orbit_count(rank, corank) - gaussian(relation_dimension, corank)


@cache
def bounds():
    kernels = {
        15: refined_seed(15) + shear_replacement(15, 10),
        16: frattini_order_512(16) + shear_replacement(16, 9),
    }
    with patch.object(high_rank_tables, 'orbit_count', shear_orbit_count), patch.object(
        high_rank_32768, 'orbit_count', shear_orbit_count,
    ):
        kernels.update(high_rank_tables.bounds.__wrapped__(17))
    if set(kernels) != set(range(15, 26)):
        raise AssertionError('The calculation must cover ranks 15 through 25')
    return {
        rank: count * (2**rank + order_three_actions(rank))
        for rank, count in kernels.items()
    }


if __name__ == '__main__':
    subtotal = sum(bounds().values())
    numerator, denominator = higman_lower(17, 10)
    if 2**26 * subtotal * denominator >= numerator:
        raise AssertionError('The normal Sylow subtotal exceeded its comparison allowance')
    for rank, count in sorted(bounds().items()):
        print(rank, log2(count))
    print('High-rank subtotal log2', log2(subtotal))
