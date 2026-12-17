"""Bound ranks one through nine for comparison exponents 30 through 52."""

from functools import cache
from math import log2
from unittest.mock import patch

import normal_low_ranks_m27
from cohomology_12288 import higman_lower


@cache
def bounds(m):
    normal_low_ranks_m27.bounds.cache_clear()
    try:
        with patch.object(normal_low_ranks_m27, 'TARGET', m - 2):
            return normal_low_ranks_m27.bounds()
    finally:
        normal_low_ranks_m27.bounds.cache_clear()


def bound(m):
    return sum(bounds(m).values())


def main():
    for m in range(30, 53):
        quotient_rank = (2 * m - 1) // 3
        numerator, denominator = higman_lower(quotient_rank, m - quotient_rank)
        total = bound(m)
        if set(bounds(m)) != set(range(1, 10)):
            raise AssertionError(f'The rank bounds at m={m} must cover ranks one through nine')
        if 2**37 * total * denominator >= numerator:
            raise AssertionError(f'The low-rank bound at m={m} exceeded its comparison allowance')
        margin = log2(numerator) - log2(denominator) - log2(total)
        print(f'm={m} upper exponent={log2(total):.9f} comparison margin={margin:.9f}')


if __name__ == '__main__':
    main()
