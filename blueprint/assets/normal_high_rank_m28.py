"""Bound normal Sylow ranks 16 through 26 for groups of order 3*2^26."""

from functools import cache
from math import log2
from unittest.mock import patch

from cohomology_12288 import higman_lower, order_three_actions
from normal_high_rank_m27 import shear_replacement
from normal_rank_thirteen_m26 import refined_seed
from order_12582912 import high_rank_32768, high_rank_tables, shear_orbit_count
from order_6291456 import frattini_order_512


@cache
def bounds():
    kernels = {
        16: refined_seed(16) + shear_replacement(16, 10),
        17: frattini_order_512(17) + shear_replacement(17, 9),
    }
    with patch.object(high_rank_tables, 'orbit_count', shear_orbit_count), patch.object(
        high_rank_32768, 'orbit_count', shear_orbit_count,
    ):
        kernels.update(high_rank_tables.bounds.__wrapped__(18))
    if set(kernels) != set(range(16, 27)):
        raise AssertionError('The calculation must cover ranks 16 through 26')
    return {
        rank: count * (2**rank + order_three_actions(rank))
        for rank, count in kernels.items()
    }


if __name__ == '__main__':
    subtotal = sum(bounds().values())
    numerator, denominator = higman_lower(18, 10)
    if 2**35 * subtotal * denominator >= numerator:
        raise AssertionError('The normal Sylow subtotal exceeded its comparison allowance')
    for rank, count in sorted(bounds().items()):
        print(rank, log2(count))
    print('High-rank subtotal log2', log2(subtotal))
