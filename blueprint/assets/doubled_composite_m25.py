"""Exact comparisons for seven doubled composite exceptions at m=25."""

from fractions import Fraction
from math import log2

from cofactor_117_m23 import solvable_117
from cohomology_12288 import higman_lower
from cofactors_15_45 import actions_45, group_bound as bound_45_profile, small_cofactor_bound
from cofactors_27_63_m23 import solvable_27, solvable_63
from order_3145728 import bound as bound_3145728
from order_6684672 import bound as solvable_51
from other_32768 import nontrivial, solvable_bound as fitting_bound
from screen_16777216 import kernels
from solvable_composite_m25 import use_m25_bounds


def bounds():
    with use_m25_bounds():
        calculators = (
            (9, 21, lambda: small_cofactor_bound(9, 21, kernels)),
            (15, 21, lambda: small_cofactor_bound(15, 21, kernels)),
            (27, 20, lambda: solvable_27(kernels, sylow_exponent=20,
                                         bound_trivial_quotient=bound_3145728)),
            (45, 19, lambda: sum(bound_45_profile(19, *profile, kernels) for profile in actions_45())),
            (51, 19, lambda: solvable_51(sylow_exponent=19, kernel_bound=kernels)),
            (63, 19, lambda: solvable_63(fitting_bound, nontrivial, sylow_exponent=19)),
            (117, 18, lambda: solvable_117(fitting_bound, nontrivial, sylow_exponent=18)),
        )
        result = {}
        for odd_part, exponent, calculate in calculators:
            result[odd_part << exponent] = calculate()
    return result


def main():
    lower = max(Fraction(*higman_lower(d, 25 - d)) for d in range(1, 25))
    estimates = bounds()
    for order, count in sorted(estimates.items()):
        print(order, log2(count), flush=True)
    upper = sum(estimates.values())
    if 32 * upper >= lower:
        raise AssertionError('The seven doubled orders exceeded their comparison bound')
    print('Combined bound', round(log2(upper), 9), flush=True)


if __name__ == '__main__':
    main()
