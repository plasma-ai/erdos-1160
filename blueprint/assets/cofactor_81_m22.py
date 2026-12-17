"""Bound the groups with odd cofactor 81 using smaller Fitting presentations."""

from math import log2

from cohomology_12288 import higman_lower
from other_32768 import cohomology_bound


def solvable_81(exponent, fitting_bound, nontrivial, group_bound):
    total = fitting_bound(81 * 2**exponent)
    factors = ((3, 3),)
    extension_choices = cohomology_bound(3, 27)
    profiles = (
        (32, 11232, 1, ((3, 3), (4, 4), (5, 4))),
        (16, 432, group_bound(27), ((3, 3), (4, 3))),
    )
    for outer_two, outer_order, count, presentation_bounds in profiles:
        for quotient_exponent, generators in presentation_bounds:
            if quotient_exponent > exponent:
                continue
            kernel_exponent = exponent - quotient_exponent
            choices = count * outer_two**quotient_exponent * outer_order * extension_choices
            previous_generators = quotient_exponent + 1
            relations = previous_generators * (previous_generators + 1) // 2
            total += choices * (
                nontrivial(kernel_exponent, factors, 2, generators, relations + generators)
                - nontrivial(kernel_exponent, factors, 2, previous_generators, relations)
            )
    return total


def main():
    from screen_1048576 import group_bound
    from other_32768 import nontrivial, solvable_bound

    upper = solvable_81(15, solvable_bound, nontrivial, group_bound)
    numerator, denominator = higman_lower(14, 8)
    assert upper < 2**570
    assert upper * denominator < numerator
    print('Group count upper bound', upper, log2(upper))


if __name__ == '__main__':
    main()
