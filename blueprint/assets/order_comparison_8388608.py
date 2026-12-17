"""Verify the new group orders at m=23."""

from concurrent.futures import ProcessPoolExecutor
from math import log2

from cofactor_81_m23 import solvable_81
from cofactor_117_m23 import solvable_117
from cofactor_243_m23 import bound as bound_243
from cohomology_12288 import higman_lower
from cofactors_5_9_15_45_m23 import bounds as small_cofactor_bounds
from cofactors_27_63_m22 import solvable_63
from cofactors_27_63_m23 import solvable_27
from nonsolvable_8388608 import POSSIBLE_ORDERS, nonsolvable_bound
from order_6291456 import bound as bound_6291456
from order_6684672 import bound as bound_6684672
from other_32768 import nontrivial, solvable_bound as fitting_bound
from order_comparison_2097152 import odd_upper
from screen_8388608 import LIMIT, LOW, group_bound, kernels, screen, use_m23_bounds


def dedicated_bounds():
    with use_m23_bounds():
        bounds = small_cofactor_bounds(kernels)
        bounds.update({
            5308416: solvable_81(16, fitting_bound, nontrivial, group_bound),
            6291456: bound_6291456(),
            6684672: bound_6684672(),
            7077888: solvable_27(kernels),
            7667712: solvable_117(fitting_bound, nontrivial),
            7962624: bound_243(),
            8257536: solvable_63(fitting_bound, nontrivial, sylow_exponent=17),
        })
    return bounds


def upper_half_sum():
    numerator, denominator = higman_lower(15, 8)
    midpoint = (LOW + LIMIT) // 2
    with ProcessPoolExecutor(max_workers=2) as pool:
        first = pool.submit(screen, LOW + 2, midpoint)
        second = pool.submit(screen, midpoint, LIMIT)
        dedicated = dedicated_bounds()
        print('Dedicated solvable bounds', [(n, log2(u)) for n, u in sorted(dedicated.items())],
              flush=True)
        left, _, left_sum = first.result()
        right, _, right_sum = second.result()
    assert len(dedicated) == 11
    assert {order for _, order in left + right} == set(dedicated)
    solvable = left_sum + right_sum + sum(dedicated.values())
    nonsolvable = sum(nonsolvable_bound(order) for order in POSSIBLE_ORDERS)
    odd = odd_upper(23)
    assert nonsolvable < 2**660
    assert odd < 2**646
    total = solvable + nonsolvable + odd
    assert total < 2**674
    assert total * denominator < numerator

    print('Solvable, nonsolvable and odd subtotal exponents',
          log2(solvable), log2(nonsolvable), log2(odd))
    print('Upper-half sum bound', total, log2(total))
    return total


if __name__ == '__main__':
    upper_half_sum()
