"""Verify the pointwise and cumulative group-count comparisons at m=26."""

from fractions import Fraction
from math import log2

from pathlib import Path
import sys

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser

from cofactor21_m26 import bound as bound_21
from cofactor_three_m26 import bound as bound_3
from cohomology_12288 import higman_lower
from cumulative_131072 import disjoint_family_limit
from doubled_composite_m26 import bounds as doubled_bounds
from nonsolvable_67108864 import POSSIBLE_ORDERS, nonsolvable_bound
from prime_odd_parts_m25 import subtotals as prime_subtotals
from prime_odd_parts_m26 import kernel_bound
from prime_square_odd_parts_m26 import bounds as prime_square_bounds
from order_comparison_2097152 import odd_upper
from solvable_composite_m26 import explicit_bounds
from solvable_odd_heavy_m26 import bounds as odd_heavy_bounds


EXPONENT = 26


def dedicated_bounds():
    dedicated = doubled_bounds()
    dedicated.update(prime_square_bounds())
    dedicated.update(odd_heavy_bounds())
    dedicated[21 << 21] = bound_21()
    return dedicated


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    lower = max(Fraction(*higman_lower(rank, EXPONENT - rank)) for rank in range(1, EXPONENT))
    checker.check('The maximizing Higman parameters are (17, 9)', lower == Fraction(*higman_lower(17, 9)))
    allowance = lower / 32
    outside_screen = lower / 128
    explicit = explicit_bounds(lower)
    checker.check('Exponent-type screen leaves exactly 592 even orders', len(explicit) == 592)
    exceptions = {order for order, count in explicit.items() if count >= allowance}
    dedicated = dedicated_bounds()
    checker.check('Dedicated estimates cover exactly the seventeen composite exceptions',
                  exceptions == dedicated.keys() and len(dedicated) == 17)
    ordinary = sum(count for order, count in explicit.items() if order not in exceptions)
    checker.check('Nonsolvable order screen has 752,098 possible orders', len(POSSIBLE_ORDERS) == 752098)

    three_upper = bound_3()
    components = (
        ('Odd orders', odd_upper(EXPONENT), allowance),
        ('Odd part three', three_upper, lower / 128),
        ('Prime odd part at least five',
         sum(prime_subtotals(EXPONENT, kernel_bound, small_quotient_counts=True)), allowance),
        ('Nonsolvable orders in the upper half', sum(map(nonsolvable_bound, POSSIBLE_ORDERS)), allowance),
        ('Generic explicit solvable composite orders', ordinary, allowance),
        ('Seventeen dedicated solvable composite orders', sum(dedicated.values()), allowance),
    )
    for label, subtotal, upper in components:
        checker.check(label, 0 < subtotal < upper, f'base-two exponent {log2(subtotal):.9f}')
    total = sum(subtotal for _, subtotal, _ in components) + outside_screen
    checker.check('The upper-half sum is below 11/64 of the Higman lower bound', total < 11 * lower / 64)

    previous_excluded = 27 * Fraction(*higman_lower(16, 9)) / 64
    checker.check('The exponent-25 excluded sum bound is below H/128', previous_excluded < lower / 128)
    excluded = previous_excluded + three_upper + total
    disjoint = Fraction(*disjoint_family_limit(17, 9))
    checker.check('Disjoint-family lower bound exceeds H/2', disjoint > lower / 2)
    checker.check('The sum with order 2^25 excluded is below 3H/16', excluded < 3 * lower / 16)
    checker.check('The cumulative inequality holds by the disjoint-family comparison',
                  excluded < disjoint, f'excluded upper fraction {float(excluded / disjoint):.9f}')
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
