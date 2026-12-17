"""Bound solvable groups of order 21*2^22."""

from fractions import Fraction
from functools import cache
from math import log2

from cofactor21_m25 import fixed_choices, full_odd_fitting
from cohomology_12288 import gl, higman_lower, prime_part
from order_12582912 import bound as cofactor_three
from screen_16777216 import kernels


EXPONENT = 22


def proper_odd_fitting():
    total = 6**(EXPONENT + 1) * cofactor_three()
    for j in range(2):
        n = EXPONENT - j
        for d in range(3, n + 1):
            width = n - d
            extension = 0
            for first in range(d // 3 + 1):
                for second in range(d // 3 + 1 - first):
                    if not first + second or (j and first != second):
                        continue
                    fixed = d - 3 * (first + second)
                    choices = fixed_choices(fixed, j) * gl(first, 8) * gl(second, 8)
                    lift = (fixed + first + second) * width
                    if j:
                        lift += fixed + width
                    extension = max(extension, choices << lift)
            total += kernels(n, d) * prime_part(gl(d), 7) * extension
    return total


@cache
def subtotals():
    return full_odd_fitting(EXPONENT), proper_odd_fitting()


def bound():
    return sum(subtotals())


def main():
    m = 27
    lower = max(Fraction(*higman_lower(d, m - d)) for d in range(1, m))
    full, proper = subtotals()
    total = bound()
    print('Full Fitting bound log2', log2(full))
    print('Proper Fitting bound log2', log2(proper))
    print('Combined bound log2', log2(total))
    print('Combined exact bound', total)
    if 2**128 * total >= lower:
        raise AssertionError('Cofactor twenty-one bound exceeded its comparison allowance')


if __name__ == '__main__':
    main()
