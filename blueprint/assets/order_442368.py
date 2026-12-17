"""Bound groups of order 442368 using the two-generator GL(2,3) presentation."""

from math import log2

from screen_524288 import kernels

from cohomology_12288 import higman_lower
from other_32768 import actions, nontrivial
from order_comparison_65536 import main_order_bound


def bound():
    two_exponent = 14
    full_odd_factors = ((3, 3),)
    full_fitting = 5 * sum(
        kernels(two_exponent, rank) * (actions(rank, full_odd_factors) + 32**rank)
        for rank in range(1, two_exponent + 1)
    )
    for quotient_exponent in range(1, 6):
        generators = min(quotient_exponent, 3)
        relations = generators * (generators + 1) // 2
        relations += generators * (quotient_exponent - generators)
        full_fitting += 5 * 32**generators * nontrivial(
            two_exponent - quotient_exponent, full_odd_factors, 2, generators, relations
        )

    proper_odd_factors = ((3, 2),)
    nontrivial_sl = nontrivial(two_exponent - 3, proper_odd_factors, 2, 2, 12)
    nontrivial_gl = nontrivial(two_exponent - 4, proper_odd_factors, 2, 2, 17)
    trivial_proper_fitting = 9 * 48**(two_exponent + 1) * main_order_bound()
    return full_fitting + nontrivial_sl + nontrivial_gl + trivial_proper_fitting


if __name__ == '__main__':
    upper = bound()
    numerator, denominator = higman_lower(12, 7)
    assert upper < 2**351
    assert upper * denominator < numerator
    print('Order 442368 upper bound', upper)
    print('Logarithm to base two', log2(upper))
