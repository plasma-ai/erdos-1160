"""Reuse seven cofactor-specific estimates at comparison exponent 26."""

from fractions import Fraction
from math import log2
from unittest.mock import patch

import cofactors_5_9_15_27 as elementary_complement
from cofactor_117_m23 import solvable_117
from cohomology_12288 import higman_lower
from cofactors_15_45 import actions_45, group_bound as bound_45_profile, small_cofactor_bound
from cofactors_27_63_m23 import solvable_27, solvable_63
from order_6291456 import bound as bound_6291456
from order_6684672 import bound as solvable_51
from other_32768 import nontrivial, solvable_bound as fitting_bound
from prime_odd_parts_m26 import kernel_bound
from solvable_composite_m26 import use_m26_bounds


def bounds():
    # The elementary quotient at odd part 27 uses a separate kernel table.
    with use_m26_bounds(), patch.object(elementary_complement, 'kernels', kernel_bound):
        calculators = (
            (9, 22, lambda: small_cofactor_bound(9, 22, kernel_bound)),
            (15, 22, lambda: small_cofactor_bound(15, 22, kernel_bound)),
            (27, 21, lambda: solvable_27(kernel_bound, sylow_exponent=21,
                                         bound_trivial_quotient=bound_6291456)),
            (45, 20, lambda: sum(bound_45_profile(20, *profile, kernel_bound) for profile in actions_45())),
            (51, 20, lambda: solvable_51(sylow_exponent=20, kernel_bound=kernel_bound)),
            (63, 20, lambda: solvable_63(fitting_bound, nontrivial, sylow_exponent=20)),
            (117, 19, lambda: solvable_117(fitting_bound, nontrivial, sylow_exponent=19)),
        )
        result = {}
        for odd_part, exponent, calculate in calculators:
            value = calculate()
            order = odd_part << exponent
            print('Order', order, 'odd part', odd_part, 'upper exponent', log2(value), flush=True)
            result[order] = value
        return result


def main():
    lower = max(Fraction(*higman_lower(d, 26 - d)) for d in range(1, 26))
    total = sum(bounds().values())
    print('Dedicated cofactor subtotal exponent', log2(total))
    if 32 * total >= lower:
        raise AssertionError('Doubled cofactor subtotal exceeded its comparison allowance')


if __name__ == '__main__':
    main()
