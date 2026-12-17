"""Refine two Fitting-quotient presentation bounds at m=20."""

from math import log2

from screen_1048576 import higman_lower
from fitting_65536 import bound as fitting_bound
from nonsolvable_131072 import presentation_bound
from other_32768 import cohomology_bound, nontrivial


def bound_63():
    order = 1032192
    cofactor = ((3, 1), (7, 1))
    choices = 4**2 * 12 * cohomology_bound(3, 21)
    coarse = nontrivial(12, cofactor, 2, 3, 6)
    refined = nontrivial(12, cofactor, 2, 2, 3)
    return fitting_bound(order) + choices * (refined - coarse)


def nonsolvable_63():
    order = 1032192
    return (
        presentation_bound(order // 168, 2, 4, 7)
        + presentation_bound(order // 336, 2, 4)
        + presentation_bound(order // 504, 2, 4)
    )


def bound_81():
    order = 663552
    total = fitting_bound(order)
    cofactor = ((3, 3),)
    for quotient_exponent in (4, 5):
        kernel_exponent = 13 - quotient_exponent
        choices = 32**quotient_exponent * 11232 * cohomology_bound(3, 27)
        generators = quotient_exponent + 1
        relations = generators * (generators + 1) // 2
        coarse = nontrivial(kernel_exponent, cofactor, 2, generators, relations)
        refined = nontrivial(kernel_exponent, cofactor, 2, 4, relations + 4)
        total += choices * (refined - coarse)
    return total


if __name__ == '__main__':
    numerator, denominator = higman_lower(13, 7)
    non = nonsolvable_63()
    assert non < 2**378
    print('Order 1032192 nonsolvable upper bound', non)
    for order, upper, bits in ((1032192, bound_63() + non, 410), (663552, bound_81(), 416)):
        assert upper < 2**bits
        assert upper * denominator < numerator
        print('Order', order, 'total upper bound', upper, 'log2', log2(upper))
