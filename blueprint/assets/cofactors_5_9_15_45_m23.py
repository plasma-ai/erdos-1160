"""Check the cofactor 5, 9, 15, and 45 bounds at m=23."""

from math import log2

from cohomology_12288 import higman_lower
from cofactors_5_9_27 import bound_5
from cofactors_15_45 import actions_45, group_bound, small_cofactor_bound
from screen_4194304 import kernels


def bounds(kernel_bound=kernels, *, sylow_exponent=20):
    return {
        5 * 2**sylow_exponent: bound_5(kernel_bound, sylow_exponent=sylow_exponent),
        9 * 2**(sylow_exponent - 1): small_cofactor_bound(9, sylow_exponent - 1, kernel_bound),
        15 * 2**(sylow_exponent - 1): small_cofactor_bound(15, sylow_exponent - 1, kernel_bound),
        45 * 2**(sylow_exponent - 3): sum(
            group_bound(sylow_exponent - 3, *profile, kernel_bound) for profile in actions_45()
        ),
    }


if __name__ == '__main__':
    numerator, denominator = higman_lower(15, 8)
    result = bounds()
    subtotal = sum(result.values())
    assert subtotal < 2**617
    assert subtotal * denominator < numerator
    for order, upper in sorted(result.items()):
        print(order, upper, log2(upper))
    print('Solvable subtotal', subtotal, log2(subtotal))
