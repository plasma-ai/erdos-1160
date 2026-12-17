"""Bound four solvable exceptions at comparison exponent 28."""

from math import log2
from unittest.mock import patch

import solvable_odd_heavy_m26 as fixed_sylow
from cofactors_15_45 import group_bound
from cohomology_12288 import gl, higman_lower, prime_part
from order_6291456 import kernel_rank_bounds
from prime_odd_parts_m28 import kernel_bound
from prime_square_odd_parts_m25 import actions


def index_two_odd_kernel(p, exponent):
    """Count extensions of groups of order p**exponent by C2."""
    return sum(
        p ** (exponent * rank * (exponent - rank) // 2)
        * prime_part(gl(rank, p), 2)
        for rank in range(1, exponent + 1)
    )


def bounds():
    result = {
        p**2 << exponent: sum(
            group_bound(exponent, sylow, frobenius, ranks, kernel_bound)
            for sylow, frobenius, ranks in actions(p)
        )
        for p, exponent in ((5, 23), (7, 22))
    }
    with patch.dict(fixed_sylow.RANK_BOUNDS, {21: kernel_rank_bounds}):
        result[75 << 21] = fixed_sylow.bound(21, 75)
    result[2 * 3**17] = index_two_odd_kernel(3, 17)
    return result


def main():
    result = bounds()
    for order, upper in sorted(result.items()):
        print(order, 'log2 upper', log2(upper))
    subtotal = sum(result.values())
    numerator, denominator = higman_lower(18, 10)
    if 256 * subtotal * denominator >= numerator:
        raise AssertionError('The four orders exceeded H/256')
    print('Subtotal log2 upper', log2(subtotal))


if __name__ == '__main__':
    main()
