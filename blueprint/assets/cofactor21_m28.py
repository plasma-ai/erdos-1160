"""Bound solvable groups of order 21*2^23."""

from functools import cache
from math import log2
from unittest.mock import patch

import cofactor21_m25 as earlier
from cofactor_three_m25 import bound as cofactor_three
from cohomology_12288 import higman_lower
from prime_odd_parts_m26 import kernel_bound


EXPONENT = 23


@cache
def subtotals():
    with patch.multiple(earlier, kernels=kernel_bound, cofactor_three=cofactor_three):
        return earlier.full_odd_fitting(EXPONENT), earlier.proper_odd_fitting(EXPONENT)


def bound():
    return sum(subtotals())


if __name__ == '__main__':
    numerator, denominator = higman_lower(18, 10)
    full, proper = subtotals()
    total = bound()
    if 2**128 * total * denominator >= numerator:
        raise AssertionError('The cofactor twenty-one count exceeded H/2^128')
    print('Full Fitting bound exponent', log2(full))
    print('Proper Fitting bound exponent', log2(proper))
    print('Combined bound exponent', log2(total))
