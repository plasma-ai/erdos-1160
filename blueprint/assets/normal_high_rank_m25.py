"""Exact rank 13 to 23 normal-Sylow subtotal at odd part three and m=25."""

from functools import cache
from math import log2
from unittest.mock import patch

from cohomology_12288 import higman_lower, order_three_actions
from order_12582912 import high_rank_tables, high_rank_32768, shear_orbit_count
from order_6291456 import frattini_order_512
from rank_ten_4194304 import frattini_order_1024


@cache
def bounds():
    result = {
        13: frattini_order_1024(13),
        14: frattini_order_512(14),
    }
    with patch.object(high_rank_tables, 'orbit_count', shear_orbit_count), patch.object(
        high_rank_32768, 'orbit_count', shear_orbit_count,
    ):
        result.update(high_rank_tables.bounds.__wrapped__(15))
    if set(result) != set(range(13, 24)):
        raise AssertionError('The bounds must cover precisely ranks 13 through 23')
    return {
        rank: count * (2**rank + order_three_actions(rank))
        for rank, count in result.items()
    }


if __name__ == '__main__':
    subtotal = sum(bounds().values())
    numerator, denominator = higman_lower(16, 9)
    if subtotal >= 2**881 or 512 * subtotal * denominator >= numerator:
        raise AssertionError('The high-rank subtotal exceeded the comparison allowance')
    for rank, count in sorted(bounds().items()):
        print(rank, log2(count))
    print('High-rank subtotal log2', log2(subtotal))
