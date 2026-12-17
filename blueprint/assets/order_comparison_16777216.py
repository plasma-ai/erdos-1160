"""Verify the new group orders at m=24."""

from concurrent.futures import ProcessPoolExecutor
from math import log2

from cofactor_81_m24 import solvable_81
from cofactor_117_m23 import solvable_117
from cofactor_243_m24 import bound as bound_243
from cohomology_12288 import higman_lower
from cofactors_5_9_15_45_m23 import bounds as small_cofactor_bounds
from cofactors_27_63_m22 import solvable_63
from cofactors_27_63_m23 import solvable_27
from nonsolvable_16777216 import POSSIBLE_ORDERS, nonsolvable_bound
from order_12582912 import bound as bound_12582912
from order_1572864 import bound as bound_1572864
from order_6684672 import bound as solvable_51
from other_32768 import nontrivial, solvable_bound as fitting_bound
from order_comparison_2097152 import odd_upper
from screen_16777216 import LIMIT, LOW, group_bound, kernels, screen, use_m24_bounds


def dedicated_bounds():
    with use_m24_bounds():
        bounds = small_cofactor_bounds(kernels, sylow_exponent=21)
        bounds.update({
            10616832: solvable_81(17, fitting_bound, nontrivial, group_bound),
            12582912: bound_12582912(),
            13369344: solvable_51(sylow_exponent=18, kernel_bound=kernels),
            14155776: solvable_27(
                kernels, sylow_exponent=19, bound_trivial_quotient=bound_1572864,
            ),
            15335424: solvable_117(fitting_bound, nontrivial, sylow_exponent=17),
            15925248: bound_243(),
            16515072: solvable_63(fitting_bound, nontrivial, sylow_exponent=18),
        })
    return bounds


def upper_half_sum():
    numerator, denominator = higman_lower(15, 9)
    quarter = (LIMIT - LOW) // 4
    with ProcessPoolExecutor(max_workers=4) as pool:
        workers = [
            pool.submit(screen, max(start, LOW + 2), start + quarter)
            for start in range(LOW, LIMIT, quarter)
        ]
        dedicated = dedicated_bounds()
        print('Dedicated solvable bounds', [(n, log2(u)) for n, u in sorted(dedicated.items())],
              flush=True)
        results = [worker.result() for worker in workers]

    exceptions = [order for failures, _, _ in results for _, order in failures]
    if len(exceptions) != 11 or set(exceptions) != set(dedicated):
        raise AssertionError(f'Unexpected solvable exceptions: {sorted(exceptions)}')
    solvable = sum(subtotal for _, _, subtotal in results) + sum(dedicated.values())
    nonsolvable = sum(nonsolvable_bound(order) for order in POSSIBLE_ORDERS)
    odd = odd_upper(24)
    if nonsolvable >= 2**763 or odd >= 2**717:
        raise AssertionError('The nonsolvable or odd-order subtotal exceeded its bound')
    total = solvable + nonsolvable + odd
    if total >= 2**777 or total * denominator >= numerator:
        raise AssertionError('The upper-half sum exceeded its comparison bound')

    print('Solvable, nonsolvable and odd subtotal exponents',
          log2(solvable), log2(nonsolvable), log2(odd))
    print('Upper-half sum bound', total, log2(total))
    return total


if __name__ == '__main__':
    upper_half_sum()
