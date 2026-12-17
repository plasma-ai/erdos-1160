"""Use rank-specific presentations for two cofactor-81 Fitting cases."""

from math import log2

from cofactor_81_m23 import solvable_81 as previous_bound
from cohomology_12288 import gl, higman_lower, prime_part
from other_32768 import cohomology_bound


def solvable_81(exponent, fitting_bound, nontrivial, group_bound):
    total = previous_bound(exponent, fitting_bound, nontrivial, group_bound)
    if exponent >= 2:
        kernel_exponent = exponent - 2
        factors = ((3, 3),)
        choices = 32**2 * 11232 + group_bound(27) * 16**2 * 432
        total += choices * cohomology_bound(3, 27) * (
            nontrivial(kernel_exponent, factors, 2, 2, 8)
            - nontrivial(kernel_exponent, factors, 2, 3, 6)
        )

    outer_two = prime_part(gl(4, 3), 2)
    factors = ((3, 4),)
    for j in range(5, min(exponent, outer_two.bit_length() - 1) + 1):
        kernel_exponent = exponent - j
        total += (
            outer_two**4 * nontrivial(kernel_exponent, factors, 2, 4, 4*j - 6)
            - outer_two**j * nontrivial(kernel_exponent, factors, 2, j, j*(j+1)//2)
        )
    return total


def main():
    from other_32768 import nontrivial, solvable_bound
    from screen_8388608 import group_bound, use_m23_bounds

    with use_m23_bounds():
        upper = solvable_81(17, solvable_bound, nontrivial, group_bound)
    numerator, denominator = higman_lower(15, 9)
    print('Group count upper bound', upper, log2(upper), flush=True)
    if upper >= 2**769 or 2**8 * upper * denominator >= numerator:
        raise AssertionError('The cofactor-81 estimate exceeded its comparison bound')


if __name__ == '__main__':
    main()
