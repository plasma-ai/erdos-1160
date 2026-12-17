"""Check the pointwise group-count comparisons for 28 <= m <= 64."""

from fractions import Fraction
from pathlib import Path
from subprocess import run
import sys

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser

from run_local_computation import python_command
from solvable_odd_parts_at_least_33 import higman, large_odd_bounds


SUBPROOFS = (
    ('Exponent 28', 'order_comparison_268435456.py'),
    ('Exponents 29 through 32', 'cumulative_29_32.py'),
    ('Odd part three in the upper half at exponents 33 through 37', 'cofactor_three_m33_37.py'),
    ('Odd part three in the upper half at exponents 38 through 41', 'cofactor_three_m38_41.py'),
    ('Cumulative odd part three at exponents 33 through 41', 'cofactor_three_cumulative_33_41.py'),
    ('Odd part three from exponent 42', 'cofactor_three_moving_frattini_42.py'),
    ('Odd parts five and seven', 'prime_five_seven_middle.py'),
    ('Odd parts eleven and thirteen', 'cofactors_11_13_middle.py'),
    ('Solvable odd parts nine and fifteen', 'cofactors_9_15_middle_coset.py'),
    ('Six fixed solvable odd parts from seventeen through thirty-one', 'solvable_odd_parts_17_19_21_23_29_31.py'),
    ('Odd part twenty-five', 'prime_square_twenty_five_bridge.py'),
    ('Odd part twenty-seven', 'cofactor_27_middle.py'),
    ('Solvable odd parts at least thirty-three', 'solvable_odd_parts_at_least_33.py'),
    ('Finite rank inputs', 'verify_transition_rank_tables.py'),
    ('Absolute nonsolvable counts through exponent 42', 'nonsolvable_absolute_33.py'),
    ('Nonsolvable counts at exponents 43 through 64', 'nonsolvable_mixed_43.py'),
    ('Odd orders', 'odd_order_comparison.py'),
)


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    sources = Path(__file__).resolve().parent
    for label, script in SUBPROOFS:
        result = run(python_command(sources / script))
        checker.check(label, result.returncode == 0)
        if result.returncode != 0:
            return checker.finish()

    large = large_odd_bounds(42, 33)
    checker.check('Absolute solvable bounds for every exponent 33 through 42',
                  set(large) == set(range(33,43))
                  and all(higman(m)-upper > 12 for m,upper in large.items()))
    small = sum(Fraction(1,2**exponent) for exponent in (9,23,17,10,189,21))
    early = small + Fraction(1,4096) + Fraction(1,256)
    late = small + Fraction(7,16) + Fraction(25,1024)
    checker.check('Mixed-even comparison for exponents 33 through 41',
                  early + Fraction(1,16) < Fraction(1,4))
    checker.check('Mixed-even comparison at exponent 42',
                  early + Fraction(1,8) < Fraction(1,4))
    checker.check('Mixed-even comparison for exponents 43 through 64',
                  late + Fraction(1,8) < Fraction(5,8))
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
