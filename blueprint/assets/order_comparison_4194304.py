"""Verify the new group orders at m=22."""

from math import log2

from cofactor_81_m22 import solvable_81
from cofactor_243_m22 import bound as bound_243
from cohomology_12288 import higman_lower
from cofactors_5_9_15_45_m22 import bounds as small_cofactor_bounds
from cofactors_5_9_27 import bound_27
from cofactors_27_63_m22 import solvable_63
from nonsolvable_4194304 import POSSIBLE_ORDERS, nonsolvable_bound
from order_393216 import bound as bound_393216
from order_3145728 import bound as bound_3145728
from order_3188646 import bound as bound_3188646
from order_3342336 import bound as bound_3342336
from other_32768 import nontrivial, solvable_bound as fitting_bound
from order_comparison_2097152 import odd_upper
from screen_4194304 import group_bound, kernels, screen, use_m22_bounds


def dedicated_bounds():
    with use_m22_bounds():
        bounds = small_cofactor_bounds(kernels)
        bounds.update({
            2654208: solvable_81(15, fitting_bound, nontrivial, group_bound),
            3145728: bound_3145728(),
            3188646: bound_3188646(),
            3342336: bound_3342336(),
            3538944: bound_27(kernels, sylow_exponent=17, bound_trivial_quotient=bound_393216),
            3981312: bound_243(),
            4128768: solvable_63(fitting_bound, nontrivial),
        })
    return bounds


def upper_half_sum():
    numerator, denominator = higman_lower(14, 8)
    dedicated = dedicated_bounds()
    print('Dedicated solvable bounds', [(n, log2(u)) for n, u in sorted(dedicated.items())],
          flush=True)
    failures, _, passing_sum = screen()
    assert len(dedicated) == 11
    assert {order for _, order in failures} == set(dedicated)
    solvable = passing_sum + sum(dedicated.values())
    nonsolvable = sum(nonsolvable_bound(order) for order in POSSIBLE_ORDERS)
    odd = odd_upper(22)
    assert nonsolvable < 2**561
    assert odd < 2**556
    total = solvable + nonsolvable + odd
    assert total < 2**579
    assert total * denominator < numerator

    print('Solvable, nonsolvable and odd subtotal exponents',
          log2(solvable), log2(nonsolvable), log2(odd))
    print('Upper-half sum bound', total, log2(total))
    return total


if __name__ == '__main__':
    upper_half_sum()
