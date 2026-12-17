"""Bound the solvable groups of order 81*2^21 with the fixed Sylow count."""

from math import log2
from unittest.mock import patch

import solvable_odd_heavy_m26 as fixed_sylow
from cohomology_12288 import higman_lower
from order_6291456 import kernel_rank_bounds


SYLOW_EXPONENT = 21
ODD_PART = 81
ORDER = ODD_PART << SYLOW_EXPONENT


def bound():
    with patch.dict(fixed_sylow.RANK_BOUNDS, {SYLOW_EXPONENT: kernel_rank_bounds}):
        return fixed_sylow.bound(SYLOW_EXPONENT, ODD_PART)


def main():
    numerator, denominator = higman_lower(18, 10)
    upper = bound()
    if 256 * upper * denominator >= numerator:
        raise AssertionError('The solvable group count exceeded H/256')
    print('Order', ORDER, 'solvable upper exponent', log2(upper))
    print('Upper bound as a fraction of the Higman lower bound', upper * denominator / numerator)


if __name__ == '__main__':
    main()
