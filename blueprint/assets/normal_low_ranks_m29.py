"""Bound ranks one through nine in the exponent-29 normal Sylow comparison."""

from functools import cache
from math import log2
from unittest.mock import patch

import normal_low_ranks_m27
from cohomology_12288 import higman_lower


@cache
def bounds():
    normal_low_ranks_m27.bounds.cache_clear()
    try:
        with patch.object(normal_low_ranks_m27, 'TARGET', 27):
            return normal_low_ranks_m27.bounds()
    finally:
        normal_low_ranks_m27.bounds.cache_clear()


def bound():
    return sum(bounds().values())


if __name__ == '__main__':
    total = bound()
    numerator, denominator = higman_lower(19, 10)
    if set(bounds()) != set(range(1, 10)):
        raise AssertionError('The rank bounds must cover exactly ranks one through nine')
    if 2**23 * total * denominator >= numerator:
        raise AssertionError('The low-rank subtotal exceeded its comparison allowance')
    if 2**62 * (total - bounds()[9]) * denominator >= numerator:
        raise AssertionError('The rank-one-through-eight subtotal exceeded its comparison allowance')
    for rank, count in sorted(bounds().items()):
        print(rank, log2(count))
    print('Low-rank subtotal exponent', log2(total))
    print('Fraction of Higman lower bound', total * denominator / numerator)
