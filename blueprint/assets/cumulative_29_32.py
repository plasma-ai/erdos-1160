"""Check the group-count comparisons at exponents 29 through 32."""

from fractions import Fraction

from pathlib import Path
import sys

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser

from cofactor_three_m29 import bound as cofactor_three_29
from cofactor_three_m30 import bound as cofactor_three_30_to_32
from cohomology_12288 import higman_lower
from cumulative_131072 import disjoint_family_limit
from nonsolvable_m28 import bound as nonsolvable_bound
from odd_order_comparison import L, M, ceil_fraction, leading, verify_polynomial_regions


def higman_comparators(m):
    dimension = max(range(1, m), key=lambda d: Fraction(*higman_lower(d, m - d)))
    width = m - dimension
    return Fraction(*higman_lower(dimension, width)), Fraction(*disjoint_family_limit(dimension, width))


def odd_upper(m):
    cubic_cap = max(leading(M / m), Fraction(106119869, 1978032000))
    mixed = 2**ceil_fraction(m**3 * cubic_cap + Fraction(5 * m, 2))
    prime_powers = 2**ceil_fraction(Fraction(m**3, 8) / L**2 + Fraction(m, 2) + m / L)
    return mixed + prime_powers + 2**m


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    verify_polynomial_regions()
    removed_largest = Fraction(15, 64) * higman_comparators(28)[0]
    other_solvable = sum(Fraction(1, 2**shift) for shift in (8, 17, 10, 189, 21, 11))
    for m, allowance in ((29, 128), (30, 1024), (31, 8192), (32, 32)):
        higman, disjoint = higman_comparators(m)
        three = cofactor_three_29() if m == 29 else cofactor_three_30_to_32(m)
        checker.check(f'At m={m}, odd part three is below H/{allowance}', three * allowance < higman)
        nonsolvable = nonsolvable_bound(m)
        checker.check(f'At m={m}, the nonsolvable subtotal is below H/32', nonsolvable * 32 < higman)
        upper_half = three + nonsolvable + odd_upper(m) + other_solvable * higman
        # The order 3 * 2**(m - 2) also bounds the restored power of two.
        removed_largest += three + upper_half
        checker.check(f'At m={m}, all orders except the largest prior power fit the disjoint family',
                      removed_largest < disjoint,
                      f'upper bound is {float(removed_largest / disjoint):.9%} of the lower bound')
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
