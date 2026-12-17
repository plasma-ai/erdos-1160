"""Check the exact group-count comparisons for m >= 331."""

from fractions import Fraction
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import sys

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser

from all_group_moderate_odd_part import main as check_moderate_odd_part
from all_groups_odd_part_at_least_seventeen import CUTOFF as large_cutoff
from all_groups_odd_part_at_least_seventeen import main as check_large_odd_part
from cofactor_three_all_ordinary import check as check_high_rank_strict
from cofactor_three_cutoff_320 import check as check_cofactor_three
from joint_nine_fifteen import CUTOFF as joint_cutoff
from joint_nine_fifteen import check as check_nine_fifteen
from low_rank_saturated_tail import check_tail as check_low_rank_tail
from low_rank_strict_nonsaturation import check as check_low_rank_strict
from nonsolvable_cofactor_fifteen import main as check_nonsolvable_fifteen
from prime_cofactor_uniform_331 import check_comparisons as check_prime
from s3_class_two_intermediate import check as check_s3_class_two
from s3_deeper_intermediate import check as check_s3_deeper
from solvable_cofactors_9_15 import check as check_solvable_nine_fifteen


def check_finite_profiles(checker):
    sources = Path(__file__).resolve().parent
    # The verifiers write directly to the same output as the Python checks.
    sys.stdout.flush()
    with TemporaryDirectory() as directory:
        for name in ('low_rank_saturated_finite', 's3_intermediate_finite'):
            verifier = Path(directory) / name
            run(
                ['c++', '-std=c++17', '-O2', '-Werror', str(sources / f'{name}.cpp'), '-o', str(verifier)],
                check=True,
            )
            run([str(verifier)], check=True)
            if name == 'low_rank_saturated_finite':
                run([str(verifier), '--cofactor-fifteen'], check=True)
    checker.check('Finite low-rank and intermediate S3 profiles', True)


def check_allowances(checker, three, prime, joint, large):
    # The joint estimate supplies both rows of the five-family comparison.
    checker.check('Odd part three', three < Fraction(1, 8))
    checker.check('Prime odd parts five through thirteen', prime < Fraction(1, 8))
    checker.check('Solvable groups of odd part nine or fifteen', joint < Fraction(1, 8))
    checker.check('Nonsolvable groups of odd part fifteen', joint < Fraction(1, 4))
    checker.check('Odd parts at least seventeen', large < Fraction(1, 4))
    checker.check('Joint bound for odd parts nine and fifteen', joint < Fraction(1, 256))
    checker.check('Four-family bound in the paper', three + prime + joint + large < Fraction(129, 256))
    checker.check('Sum of the five bounds in Lean', three + prime + 2 * joint + large < Fraction(7, 8))


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    for label, check in (
        ('Strictly nonsaturated kernels at low rank', check_low_rank_strict),
        ('Strictly nonsaturated kernels at high rank', check_high_rank_strict),
        ('Positive-depth intermediate S3 comparison', check_s3_deeper),
        ('Class-two intermediate S3 comparison', check_s3_class_two),
        ('Separate solvable estimate for odd parts nine and fifteen', check_solvable_nine_fifteen),
        ('Separate nonsolvable estimate for odd part fifteen', check_nonsolvable_fifteen),
    ):
        check()
        checker.check(label, True)
    moderate = check_moderate_odd_part()
    bounded, absolute = check_large_odd_part()
    # Use the absolute estimate through m = 531 and the fixed cutoff from m = 532.
    large = bounded + max(absolute, moderate)
    three_cutoff, three = check_cofactor_three()
    prime_cutoff, prime = check_prime(checker)
    joint = check_nine_fifteen()
    class_two, deeper = check_low_rank_tail()
    checker.check('Saturated low-rank tail intervals', class_two > 0 and deeper > 0)
    check_finite_profiles(checker)

    cutoffs = (three_cutoff, prime_cutoff, joint_cutoff, large_cutoff)
    checker.check('All families apply from exponent 331', max(cutoffs) == 331)
    check_allowances(checker, three, prime, joint, large)
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
