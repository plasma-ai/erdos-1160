"""Apply the fixed Sylow bounds to the seven doubled orders at m=27."""

from math import log2
from unittest.mock import patch

import solvable_odd_heavy_m26 as previous
from cohomology_12288 import higman_lower
from order_3145728 import kernel_rank_bounds as ranks_at_20


def bounds():
    with patch.dict(previous.RANK_BOUNDS, {20: ranks_at_20}):
        return {odd_part << (a + 1): previous.bound(a + 1, odd_part)
                for a, odd_part in previous.ORDERS}


if __name__ == '__main__':
    upper = bounds()
    for order, value in upper.items():
        print('Order', order, 'solvable exponent', log2(value))
    total = sum(upper.values())
    numerator, denominator = higman_lower(17, 10)
    print('Aggregate exponent', log2(total))
    if 32 * total * denominator >= numerator:
        raise AssertionError('The seven solvable counts exceeded their comparison allowance')
