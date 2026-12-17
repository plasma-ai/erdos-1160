"""Bound groups of order 243*2^15 with previous quotient comparisons."""

from functools import cache
from math import log2

from cofactor_243_m22 import extension_terms
from cohomology_12288 import higman_lower
from minimal_normal_65536 import factors, solvable_bound
from screen_8388608 import group_bound, kernels, use_m23_bounds


ORDER = 243 * 2**15


def prime_power_bound(prime, exponent):
    if prime == 2:
        return sum(kernels(exponent, rank) for rank in range(1, exponent + 1))
    return sum(prime**(exponent * rank * (exponent - rank) // 2)
               for rank in range(1, exponent + 1))


@cache
def quotient_bound(order):
    if order == 1:
        return 1
    factorization = factors(order)
    upper = min(solvable_bound(order), group_bound(order))
    if len(factorization) == 1:
        prime, exponent = next(iter(factorization.items()))
        return min(upper, prime_power_bound(prime, exponent))
    return min(upper, sum(value for _, _, _, value in extension_terms(order, quotient_bound)))


@cache
def bound():
    with use_m23_bounds():
        return sum(value for _, _, _, value in extension_terms(ORDER, quotient_bound))


if __name__ == '__main__':
    numerator, denominator = higman_lower(15, 8)
    upper = bound()
    assert upper < 2**646
    assert 16 * upper * denominator < numerator
    print('Group count upper bound', upper, log2(upper))
