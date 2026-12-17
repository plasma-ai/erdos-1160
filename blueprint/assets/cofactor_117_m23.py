"""Refine the Fitting quotient presentations at order 117*2^16."""

from math import log2

from cohomology_12288 import higman_lower
from other_32768 import cohomology_bound


ORDER = 117 * 2**16


def solvable_117(fitting_bound, nontrivial, *, sylow_exponent=16):
    total = fitting_bound(117 * 2**sylow_exponent)
    cases = (
        (((3, 1), (13, 1)), 8, 24 * cohomology_bound(3, 39), 1,
         ((1, 1, 1), (2, 2, 3), (3, 2, 3))),
        (((3, 1), (13, 1)), 8, 1, 0, ((3, 2, 3),)),
        (((3, 2), (13, 1)), 64, 1, 0, ((4, 3, 9), (5, 3, 12), (6, 3, 15))),
    )
    for factors, outer_two, choices, odd_generators, presentations in cases:
        for j, generators, relations in presentations:
            old_generators = j + odd_generators
            old_relations = old_generators * (old_generators + 1) // 2
            total += outer_two**j * choices * (
                nontrivial(sylow_exponent - j, factors, 2, generators, relations)
                - nontrivial(sylow_exponent - j, factors, 2, old_generators, old_relations)
            )
    return total


def main():
    from other_32768 import nontrivial, solvable_bound
    from screen_4194304 import use_m22_bounds

    with use_m22_bounds():
        upper = solvable_117(solvable_bound, nontrivial)
    numerator, denominator = higman_lower(15, 8)
    assert upper < 2**546
    assert upper * denominator < numerator
    print(ORDER, upper, log2(upper))


if __name__ == '__main__':
    main()
