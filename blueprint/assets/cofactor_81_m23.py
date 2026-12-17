"""Bound the groups with odd cofactor 81 using the order-48 presentation."""

from math import log2

from cofactor_81_m22 import solvable_81 as previous_bound
from cohomology_12288 import higman_lower
from other_32768 import cohomology_bound


def solvable_81(exponent, fitting_bound, nontrivial, group_bound):
    total = previous_bound(exponent, fitting_bound, nontrivial, group_bound)
    quotient_exponent = 4
    if exponent >= quotient_exponent:
        kernel_exponent = exponent - quotient_exponent
        factors = ((3, 3),)
        choices = 32**quotient_exponent * 11232 * cohomology_bound(3, 27)
        total += choices * (
            nontrivial(kernel_exponent, factors, 2, 4, 13)
            - nontrivial(kernel_exponent, factors, 2, 4, 19)
        )
    return total


def main():
    from screen_1048576 import group_bound
    from other_32768 import nontrivial, solvable_bound

    upper = solvable_81(16, solvable_bound, nontrivial, group_bound)
    numerator, denominator = higman_lower(15, 8)
    assert upper < 2**668
    assert upper * denominator < numerator
    print('Group count upper bound', upper, log2(upper))


if __name__ == '__main__':
    main()
