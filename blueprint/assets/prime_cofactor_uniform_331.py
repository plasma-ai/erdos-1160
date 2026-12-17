"""Check the group-count bounds for prime odd cofactors at m >= 331."""

from fractions import Fraction
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import sys

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser

from low_rank_saturated_tail import check_tail
from low_rank_strict_nonsaturation import check as check_strict


def higman(exponent):
    return (
        Fraction(2 * exponent**3, 27)
        - Fraction(4 * exponent**2, 9)
        + Fraction(2 * exponent, 9)
        - 2
    )


def check_comparisons(checker):
    comparison_cutoff = 331
    kernel_cutoff = 265
    high_rank_cutoff = 166

    # The small-kernel gap, divided by m^2, is increasing for m >= 331.
    absolute_upper = (
        Fraction(8 * comparison_cutoff**3, 125)
        + Fraction(16 * comparison_cutoff**2, 25)
        + Fraction(32 * comparison_cutoff, 5)
        + 2
    )
    checker.check('Positive difference of cubic coefficients', Fraction(2, 27) > Fraction(8, 125))
    checker.check('Monotone normalized small-kernel difference', Fraction(32, 5) > Fraction(2, 9))
    checker.check('Small-kernel cutoff', higman(comparison_cutoff) - absolute_upper > 5)
    checker.check('Large-kernel cutoff', 4 * comparison_cutoff // 5 + 1 == kernel_cutoff)
    checker.check('High-rank cutoff', 5 * kernel_cutoff // 8 + 1 == high_rank_cutoff)

    # At low rank, bound the fixed-kernel weights at b=3 and b=4.
    n = kernel_cutoff
    strict_weight = Fraction(55 * n**2, 128) + 13
    saturated_count = Fraction(2 * n**3, 27) - Fraction(4 * n**2, 9) - 1
    checker.check('Saturated low-rank weighted exponent', saturated_count + strict_weight < higman(n + 3) - n)
    checker.check('Abelian low-rank weighted exponent', n + strict_weight < higman(n + 3) - n)
    checker.check('Normal Sylow fixed-kernel weight', n >= 6)
    shift = Fraction(2 * n**2, 9) + Fraction(2 * n, 3) - Fraction(4, 27)
    checker.check('Exact smallest nonnormal shift', shift == higman(n + 4) - higman(n + 3))
    checker.check('Increasing Higman comparison allowance', shift > n + 2)
    excess = Fraction(25 * n**2, 128) + Fraction(9 * n, 4) - 13
    checker.check('Nonnormal Sylow fixed-kernel weight', shift - excess > 8)
    checker.check('Monotone nonnormal weight allowance', 2 * Fraction(31, 1152) * n > Fraction(19, 12))
    checker.check('Geometric sum over low-rank weights', 6 * Fraction(1, 2 ** (n - 1)) * Fraction(1, 4) < Fraction(1, 32))

    # At high rank the two quadratic gains increase after division by d.
    d = high_rank_cutoff
    checker.check('Central extension dimension', Fraction(d * (d + 1), 2) >= Fraction(8 * d, 5))
    checker.check('Normal Sylow relative gain', Fraction(d**2, 6) - Fraction(21 * d, 10) - Fraction(1, 3) >= d)
    checker.check('Nonnormal Sylow relative gain', Fraction(d**2, 10) - 2 * d >= d)
    checker.check('Geometric ratio for successive high ranks', Fraction(d + 2, d + 1) / 8 < Fraction(1, 4))
    checker.check('Geometric sum over high-rank weights', 4 * Fraction(d + 1, 2 ** (3 * (d - 1))) * Fraction(4, 3) < Fraction(1, 32))
    budget = 3 * Fraction(1, 32)
    checker.check('Sum of the three fractions', budget < Fraction(1, 8))
    return comparison_cutoff, budget


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    check_comparisons(checker)
    check_strict()
    checker.check('Strictly nonsaturated low-rank interval bounds', True)
    class_two, deeper = check_tail()
    checker.check(
        'Saturated low-rank tail interval bounds',
        class_two > 0 and deeper > 0,
    )
    finite_source = Path(__file__).with_name('low_rank_saturated_finite.cpp')
    with TemporaryDirectory() as directory:
        verifier = Path(directory) / 'low_rank_saturated_finite'
        run(['c++', '-std=c++17', '-O2', str(finite_source), '-o', str(verifier)], check=True)
        run([str(verifier)], check=True)
    checker.check('Saturated low-rank finite exponent bounds', True)
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
