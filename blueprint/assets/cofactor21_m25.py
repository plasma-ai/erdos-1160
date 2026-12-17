"""Bound solvable groups of order 21*2^20."""

from functools import cache
from math import log2

from cohomology_12288 import gl, prime_part
from cofactors_15_45 import group_bound
from odd_cofactor_262144 import unipotent_count
from order_3145728 import bound as cofactor_three
from screen_16777216 import kernels


@cache
def fixed_choices(dimension, quotient_exponent):
    total = 0
    for multiplicity in range(dimension // 2 + 1):
        trivial = dimension - 2 * multiplicity
        centralizer = gl(trivial) * gl(multiplicity, 4)
        actions = gl(dimension) // centralizer
        if quotient_exponent:
            actions *= unipotent_count(trivial, 1, 2)
            actions *= unipotent_count(multiplicity, 2, 2)
        total += actions
    return total


def proper_odd_fitting(a):
    total = 6**(a + 1) * cofactor_three()
    for j in range(2):
        n = a - j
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


def full_odd_fitting(a):
    sylow = [tuple(unit * x % 21 for x in range(21)) for unit in (1, 8, 13, 20)]
    frobenius = tuple(2 * x % 21 for x in range(21))
    return group_bound(a, sylow, frobenius, ((3, 1), (7, 1)), kernels)


def bound():
    return full_odd_fitting(20) + proper_odd_fitting(20)


if __name__ == '__main__':
    full = full_odd_fitting(20)
    proper = proper_odd_fitting(20)
    total = full + proper
    print('Full Fitting bound log2', log2(full))
    print('Proper Fitting bound log2', log2(proper))
    print('Combined bound log2', log2(total))
    if total >= 2**717:
        raise AssertionError('Cofactor twenty-one bound exceeded its target')
