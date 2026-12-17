"""Verify the pointwise and cumulative group counts at exponent 28."""

from fractions import Fraction
from math import log2

from pathlib import Path
import sys

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser

from cofactor21_m28 import bound as bound_21
from cofactor_27_m28 import bound as bound_27
from cofactor_eighty_one_m28 import bound as bound_81
from cofactor_three_m28 import bound as bound_3
from cofactors_9_15_m28 import bounds as bounds_9_15
from cofactors_45_51_m28 import bounds as bounds_45_51
from cofactors_63_117_m28 import bounds as bounds_63_117
from cohomology_12288 import higman_lower
from cumulative_131072 import disjoint_family_limit
from nonsolvable_m28 import bound as nonsolvable_upper
from odd_order_comparison import L, M, ceil_fraction, leading, verify_polynomial_regions
from prime_odd_parts_m25 import subtotals as prime_subtotals
from prime_odd_parts_m28 import kernel_bound
from prime_square_and_fitting_m28 import bounds as prime_square_and_fitting
from solvable_composite_m28 import explicit_bounds
from solvable_high_odd_m28 import bounds as high_odd_bounds


EXPONENT = 28


def odd_upper():
    verify_polynomial_regions()
    cubic_cap = max(leading(M / EXPONENT), Fraction(106119869, 1978032000))
    mixed = 2**ceil_fraction(EXPONENT**3 * cubic_cap + Fraction(5 * EXPONENT, 2))
    prime_powers = 2**ceil_fraction(Fraction(EXPONENT**3, 8) / L**2 + Fraction(EXPONENT, 2) + EXPONENT / L)
    return mixed + prime_powers + 2**EXPONENT


def dedicated_bounds():
    dedicated = {
        21 << 23: bound_21(),
        27 << 23: bound_27(),
        81 << 21: bound_81(),
    }
    for bounds in (bounds_9_15, bounds_45_51, bounds_63_117, prime_square_and_fitting, high_odd_bounds):
        new = bounds()
        if not dedicated.keys().isdisjoint(new):
            raise ValueError('Overlapping dedicated estimates')
        dedicated.update(new)
    return dedicated


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    lower = max(Fraction(*higman_lower(d, EXPONENT - d)) for d in range(1, EXPONENT))
    checker.check('The maximizing Higman parameters are (18, 10)', lower == Fraction(*higman_lower(18, 10)))
    allowance = lower / 32
    explicit = explicit_bounds(lower)
    checker.check('The exponent-type screen gives 725 explicit orders', len(explicit) == 725)
    exceptions = {order for order, count in explicit.items() if count >= allowance}
    dedicated = dedicated_bounds()
    checker.check('Dedicated estimates cover the eighteen composite exceptions',
                  exceptions == dedicated.keys() and len(dedicated) == 18)
    ordinary = sum(count for order, count in explicit.items() if order not in exceptions)
    three_upper = bound_3()
    components = (
        ('Odd orders', odd_upper()),
        ('Odd part three', three_upper),
        ('Prime odd part at least five', sum(prime_subtotals(EXPONENT, kernel_bound, small_quotient_counts=True))),
        ('Nonsolvable orders', nonsolvable_upper()),
        ('Generic explicit solvable composite orders', ordinary),
        ('Eighteen dedicated solvable composite orders', sum(dedicated.values())),
    )
    for label, subtotal in components:
        checker.check(label, 0 < subtotal < allowance, f'base-two exponent {log2(subtotal):.9f}')

    total = sum(subtotal for _, subtotal in components) + lower / 128
    checker.check('The upper-half sum is below 25/128 of the Higman lower bound', total < 25 * lower / 128)
    previous_excluded = 15 * Fraction(*higman_lower(17, 10)) / 64
    checker.check('The exponent-27 excluded sum bound is below H/128', previous_excluded < lower / 128)
    excluded = previous_excluded + three_upper + total
    disjoint = Fraction(*disjoint_family_limit(18, 10))
    checker.check('Disjoint-family lower bound exceeds H/2', disjoint > lower / 2)
    checker.check('The sum with order 2^27 excluded is below 15H/64', excluded < 15 * lower / 64)
    checker.check('The cumulative inequality holds by the disjoint-family comparison', excluded < disjoint)
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
