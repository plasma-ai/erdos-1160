"""Verify the pointwise and cumulative group-count comparisons at m=25."""

from fractions import Fraction
from math import log2

from pathlib import Path
import sys

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser

from cofactor21_m25 import bound as cofactor_twenty_one
from cofactor_three_m25 import bound as cofactor_three
from cohomology_12288 import higman_lower
from cofactors_81_243_m25 import bounds as three_power_bounds
from cumulative_131072 import disjoint_family_limit
from doubled_composite_m25 import bounds as doubled_bounds
from nonsolvable_33554432 import POSSIBLE_ORDERS, nonsolvable_bound
from prime_odd_parts_m25 import subtotals as prime_subtotals
from prime_square_odd_parts_m25 import bounds as prime_square_bounds
from order_comparison_2097152 import odd_upper
from solvable_composite_m25 import explicit_bounds
from solvable_odd_heavy_fitting import bounds as odd_heavy_bounds
from two_times_3_15 import bound as twice_three_to_fifteen


EXPONENT = 25


def dedicated_bounds():
    dedicated = doubled_bounds()
    dedicated.update(three_power_bounds())
    dedicated.update(prime_square_bounds())
    dedicated.update(odd_heavy_bounds())
    dedicated.update({
        21 << 20: cofactor_twenty_one(),
        2 * 3**15: twice_three_to_fifteen(),
    })
    return dedicated


def check_subtotal(checker, label, subtotal, upper):
    checker.check(label, 0 < subtotal < upper, f'base-two exponent {log2(subtotal):.9f}')
    return subtotal


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    lower = max(Fraction(*higman_lower(rank, EXPONENT - rank)) for rank in range(1, EXPONENT))
    checker.check('The maximizing Higman parameters are (16, 9)',
                  lower == Fraction(*higman_lower(16, 9)))
    allowance = lower / 32
    outside_screen = lower / 128
    explicit = explicit_bounds(lower)
    checker.check('Exponent-type screen leaves exactly 500 even orders', len(explicit) == 500)
    exceptions = {order for order, count in explicit.items() if count >= allowance}
    dedicated = dedicated_bounds()
    checker.check('Dedicated estimates cover exactly the sixteen composite exceptions',
                  exceptions == dedicated.keys() and len(dedicated) == 16)
    ordinary = sum(count for order, count in explicit.items() if order not in exceptions)
    checker.check('Nonsolvable order screen has 376,047 possible orders', len(POSSIBLE_ORDERS) == 376047)

    three_upper = cofactor_three()
    components = (
        ('Odd orders', odd_upper(EXPONENT), allowance),
        ('Odd part three', three_upper, lower / 8),
        ('Prime odd part at least five', sum(prime_subtotals()), allowance),
        ('Nonsolvable orders in the upper half', sum(map(nonsolvable_bound, POSSIBLE_ORDERS)), allowance),
        ('Generic explicit solvable composite orders', ordinary, allowance),
        ('Sixteen dedicated solvable composite orders', sum(dedicated.values()), allowance),
    )
    exact_subtotals = [check_subtotal(checker, *component) for component in components]
    total = sum(exact_subtotals) + outside_screen
    checker.check('The upper-half sum is below 37/128 of the Higman lower bound',
                  total < 37 * lower / 128, f'upper fraction {float(total / lower):.9f}')

    # Restore order 2^23 to the m=24 excluded sum by injecting P into P times C3.
    previous_excluded = 2**777
    checker.check('The m=24 excluded sum bound is below 1/128 of the Higman lower bound',
                  previous_excluded < lower / 128)
    excluded = previous_excluded + three_upper + total
    disjoint = Fraction(*disjoint_family_limit(16, 9))
    checker.check('The Higman family disjoint from the direct-product image exceeds H/2',
                  disjoint > lower / 2)
    checker.check('The sum with order 2^24 excluded is below 27/64 of H',
                  excluded < 27 * lower / 64)
    checker.check('The cumulative inequality holds by the disjoint-family comparison',
                  excluded < disjoint, f'excluded upper fraction {float(excluded / disjoint):.9f}')
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
