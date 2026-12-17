"""Bound the five large composite odd parts in the exponent-28 comparison."""

from math import log2
from unittest.mock import patch

import solvable_odd_heavy_m26 as fixed_sylow
from cohomology_12288 import higman_lower
from order_3145728 import kernel_rank_bounds as ranks_at_20


ORDERS = ((19, 405), (20, 135), (20, 189), (20, 225), (20, 243))


def bounds():
    with patch.dict(fixed_sylow.RANK_BOUNDS, {20: ranks_at_20}):
        return {
            odd_part << sylow_exponent: fixed_sylow.bound(sylow_exponent, odd_part)
            for sylow_exponent, odd_part in ORDERS
        }


def main():
    estimates = bounds()
    for order, upper in sorted(estimates.items()):
        print('Order', order, 'solvable exponent', log2(upper))
    total = sum(estimates.values())
    numerator, denominator = higman_lower(18, 10)
    if (total * denominator << 149) >= numerator:
        raise AssertionError('The combined fixed-Sylow count exceeded H/2^149')
    print('Combined upper exponent', log2(total))
    print('Combined exact upper bound is below H/2^149')


if __name__ == '__main__':
    main()
