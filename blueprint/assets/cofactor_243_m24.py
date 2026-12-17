"""Bound groups of order 243*2^16 using the previous exact comparisons."""

from functools import cache
from math import log2

from cofactor_243_m22 import extension_terms
from cofactor_243_m23 import prime_power_bound
from cohomology_12288 import higman_lower
from minimal_normal_65536 import factors, solvable_bound
from screen_16777216 import group_bound, use_m24_bounds


ORDER = 243 * 2**16


@cache
def quotient_bound(order):
    if order == 1:
        return 1
    factorization = factors(order)
    upper = min(solvable_bound(order), group_bound(order))
    if len(factorization) == 1:
        return min(upper, prime_power_bound(*next(iter(factorization.items()))))
    return min(upper, sum(value for _, _, _, value in extension_terms(order, quotient_bound)))


@cache
def bound():
    with use_m24_bounds():
        return sum(value for _, _, _, value in extension_terms(ORDER, quotient_bound))


if __name__ == '__main__':
    numerator, denominator = higman_lower(15, 9)
    upper = bound()
    if upper >= 2**769 or 512 * upper * denominator >= numerator:
        raise AssertionError('The cofactor-243 estimate exceeded its comparison bound')
    print('Group count upper bound', upper, log2(upper))
