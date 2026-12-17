"""Verify the pointwise and cumulative group-count comparisons at m=27."""

from fractions import Fraction
from math import log2

from pathlib import Path
import sys

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser

from cofactor21_m27 import bound as bound_21
from cofactor_three_m27 import bound as bound_3
from cohomology_12288 import higman_lower
from cumulative_131072 import disjoint_family_limit
from doubled_composite_m27 import bounds as doubled_bounds
from nonsolvable_134217728 import comparison_subtotal
from odd_order_comparison import L, M, ceil_fraction, leading
from prime_odd_parts_m25 import subtotals as prime_subtotals
from prime_odd_parts_m27 import kernel_bound
from prime_square_odd_parts_m27 import bounds as prime_square_bounds
from solvable_composite_m27 import explicit_bounds
from solvable_odd_heavy_m27 import bounds as odd_heavy_bounds


EXPONENT = 27


def odd_upper():
    m = EXPONENT
    cubic_cap = max(leading(M / m), Fraction(106119869, 1978032000))
    mixed = 2**ceil_fraction(m**3 * cubic_cap + Fraction(5 * m, 2))
    prime_powers = 2**ceil_fraction(Fraction(m**3, 8) / L**2 + Fraction(m, 2) + m / L)
    return mixed + prime_powers + 2**m


def dedicated_bounds():
    dedicated = doubled_bounds()
    dedicated.update(prime_square_bounds())
    dedicated.update(odd_heavy_bounds())
    dedicated[21 << 22] = bound_21()
    return dedicated


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    lower = max(Fraction(*higman_lower(d, EXPONENT - d)) for d in range(1, EXPONENT))
    checker.check('The maximizing Higman parameters are (17, 10)', lower == Fraction(*higman_lower(17, 10)))
    allowance = lower / 32
    explicit = explicit_bounds()
    checker.check('Exponent-type screen leaves exactly 620 even orders', len(explicit) == 620)
    exceptions = {order for order, count in explicit.items() if count >= allowance}
    dedicated = dedicated_bounds()
    checker.check('Dedicated estimates cover exactly the seventeen composite exceptions',
                  exceptions == dedicated.keys() and len(dedicated) == 17)
    ordinary = sum(count for order, count in explicit.items() if order not in exceptions)
    orders_checked, nonsolvable_upper = comparison_subtotal()
    checker.check('Nonsolvable order screen has 1,504,201 possible orders', orders_checked == 1504201)

    three_upper = bound_3()
    components = (
        ('Odd orders', odd_upper()),
        ('Odd part three', three_upper),
        ('Prime odd part at least five', sum(prime_subtotals(EXPONENT, kernel_bound, small_quotient_counts=True))),
        ('Nonsolvable orders in the upper half', nonsolvable_upper),
        ('Generic explicit solvable composite orders', ordinary),
        ('Seventeen dedicated solvable composite orders', sum(dedicated.values())),
    )
    for label, subtotal in components:
        checker.check(label, 0 < subtotal < allowance, f'base-two exponent {log2(subtotal):.9f}')
    total = sum(subtotal for _, subtotal in components) + lower / 128
    checker.check('The upper-half sum is below 25/128 of the Higman lower bound', total < 25 * lower / 128)

    previous_excluded = 3 * Fraction(*higman_lower(17, 9)) / 16
    checker.check('The exponent-26 excluded sum bound is below H/128', previous_excluded < lower / 128)
    excluded = previous_excluded + three_upper + total
    disjoint = Fraction(*disjoint_family_limit(17, 10))
    checker.check('Disjoint-family lower bound exceeds H/2', disjoint > lower / 2)
    checker.check('The sum with order 2^26 excluded is below 15H/64', excluded < 15 * lower / 64)
    checker.check('The cumulative inequality holds by the disjoint-family comparison', excluded < disjoint)
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
