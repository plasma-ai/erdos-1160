"""Check the cofactor 5, 9, 15, and 45 bounds at m=24."""

from math import log2

from cohomology_12288 import higman_lower
from cofactors_5_9_15_45_m23 import bounds as cofactor_bounds
from screen_8388608 import kernels


def bounds(kernel_bound=kernels):
    return cofactor_bounds(kernel_bound, sylow_exponent=21)


if __name__ == '__main__':
    numerator, denominator = higman_lower(15, 9)
    result = bounds()
    if set(result) != {9437184, 10485760, 11796480, 15728640}:
        raise AssertionError('The cofactor estimates have incorrect orders')
    for order, upper in sorted(result.items()):
        print(order, upper, log2(upper))
    subtotal = sum(result.values())
    if subtotal >= 2**711 or 2**66 * subtotal * denominator >= numerator:
        raise AssertionError('The solvable subtotal exceeded its comparison bound')
    print('Solvable subtotal', subtotal, log2(subtotal))
