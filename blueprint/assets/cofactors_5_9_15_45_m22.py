"""Check the cofactor 5, 9, 15, and 45 bounds at m=22."""

from functools import cache
from math import log2

from cohomology_12288 import higman_lower
from cofactors_5_9_27 import bound_5
from cofactors_15_45 import actions_45, group_bound, small_cofactor_bound
from order_1572864 import kernel_rank_bounds
from screen_2097152 import kernels as previous_kernels


ranks_at_19 = cache(kernel_rank_bounds)


def kernels(exponent, rank):
    if exponent == 19:
        return ranks_at_19()[rank]
    return previous_kernels(exponent, rank)


def bounds(kernel_bound=kernels):
    return {
        5 * 2**19: bound_5(kernel_bound, sylow_exponent=19),
        9 * 2**18: small_cofactor_bound(9, 18, kernel_bound),
        15 * 2**18: small_cofactor_bound(15, 18, kernel_bound),
        45 * 2**16: sum(group_bound(16, *profile, kernel_bound) for profile in actions_45()),
    }


if __name__ == '__main__':
    numerator, denominator = higman_lower(14, 8)
    result = bounds()
    subtotal = sum(result.values())
    assert subtotal < 2**524
    assert subtotal * denominator < numerator
    for order, upper in sorted(result.items()):
        print(order, upper, log2(upper))
    print('Solvable subtotal', subtotal, log2(subtotal))
