"""Refine the Fitting-quotient presentations for odd parts 63 and 81."""

from math import log2

from cohomology_12288 import gl, higman_lower, prime_part
from other_32768 import cohomology_bound


def solvable_63(fitting_bound, nontrivial):
    total = fitting_bound(2064384)
    factors = ((3, 1), (7, 1))
    choices = 4**2 * 12 * cohomology_bound(3, 21)
    total += choices * (nontrivial(13, factors, 2, 2, 3)
                        - nontrivial(13, factors, 2, 3, 6))
    factors = ((3, 2), (7, 1))
    total += 32**5 * (nontrivial(10, factors, 2, 3, 12)
                      - nontrivial(10, factors, 2, 5, 15))
    return total


def nonsolvable_63(group_bound):
    order = 2064384
    radical = order // 168
    choices = prime_part(gl(12), 7)
    total = group_bound(radical) * choices * radical**16
    for quotient in (336, 504):
        radical = order // quotient
        rank_cap = radical.bit_length() - 1
        total += group_bound(radical) * radical**(2 * rank_cap + 4)
    return total


def solvable_81(fitting_bound, nontrivial, group_bound):
    total = fitting_bound(1327104)
    factors = ((3, 3),)
    extension_choices = cohomology_bound(3, 27)
    for quotient_exponent in (4, 5):
        kernel_exponent = 14 - quotient_exponent
        choices = 32**quotient_exponent * 11232 * extension_choices
        generators = quotient_exponent + 1
        relations = generators * (generators + 1) // 2
        total += choices * (nontrivial(kernel_exponent, factors, 2, 4, relations + 4)
                            - nontrivial(kernel_exponent, factors, 2, generators, relations))
    choices = group_bound(27) * 16**4 * 432 * extension_choices
    total += choices * (nontrivial(10, factors, 2, 3, 18)
                        - nontrivial(10, factors, 2, 5, 15))
    return total


def main():
    # The established m=20 context suffices for all kernel and quotient orders here.
    from screen_1048576 import group_bound
    from other_32768 import nontrivial, solvable_bound

    numerator, denominator = higman_lower(13, 8)
    for order, solvable, nonsolvable, bits in (
        (2064384, solvable_63(solvable_bound, nontrivial), nonsolvable_63(group_bound), 473),
        (1327104, solvable_81(solvable_bound, nontrivial, group_bound), 0, 485),
    ):
        upper = solvable + nonsolvable
        assert upper < 2**bits
        assert upper * denominator < numerator
        print(order, 'log2 solvable bound', log2(solvable), 'log2 total bound', log2(upper))


if __name__ == '__main__':
    main()
