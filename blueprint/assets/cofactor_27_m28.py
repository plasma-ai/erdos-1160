"""Verify the comparison at order 27 times two to the twenty-third power."""

from math import log2
from unittest.mock import patch

import cofactors_5_9_15_27 as elementary_complement
import other_32768 as fitting
from cofactor_three_m25 import bound as quotient_bound
from cohomology_12288 import higman_lower
from cofactors_27_63_m23 import solvable_27
from prime_odd_parts_m26 import kernel_bound


ORDER = 27 * 2**23


def bound():
    with patch.object(elementary_complement, 'kernels', kernel_bound), patch.object(
        fitting, 'kernels', kernel_bound,
    ):
        return solvable_27(kernel_bound, sylow_exponent=23, bound_trivial_quotient=quotient_bound)


def main():
    upper = bound()
    numerator, denominator = higman_lower(18, 10)
    if not 0 < upper < 2**1262:
        raise AssertionError('The odd-part-27 upper exponent exceeded 1262')
    if not 256 * upper * denominator < numerator:
        raise AssertionError('The odd part 27 exceeded its comparison allowance')
    print('Order', ORDER, 'upper exponent', log2(upper))
    print('Power-of-two upper exponent', upper.bit_length())


if __name__ == '__main__':
    main()
