"""Check the pointwise group-count comparison for 102 <= m <= 330."""

from fractions import Fraction
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser
from run_local_computation import python_command


def check_kernel_table(checker, sources):
    with TemporaryDirectory() as directory:
        verifier = Path(directory) / 'unweighted_finite_kernels'
        source = sources / 'unweighted_finite_kernels.cpp'
        run(['c++', '-std=c++17', '-O3', '-Werror', str(source), '-o', str(verifier)], check=True)
        result = run([str(verifier), '19', '336'], check=True, capture_output=True, text=True)
    expected = (sources / 'unweighted_finite_kernels.tsv').read_text()
    checker.check('Exact finite upper exponents for all 318 kernel sizes', result.stdout == expected)


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    sources = Path(__file__).resolve().parent
    check_kernel_table(checker, sources)
    for label, script in (
        ('Solvable groups of odd part three', 'cofactor_three_cutoff_98.py'),
        ('Solvable groups of odd parts from five through fifteen', 'small_cofactor_middle.py'),
        ('Solvable odd parts at least thirty-three', 'middle_solvable_rank_split.py'),
        ('Solvable odd parts seventeen through thirty-one', 'solvable_odd_parts_17_to_31.py'),
        ('Nonsolvable odd parts greater than 32 and odd part fifteen', 'nonsolvable_middle_shells.py'),
        ('Nonsolvable odd part twenty one', 'nonsolvable_cofactor_twenty_one.py'),
    ):
        result = run(python_command(sources / script))
        checker.check(label, result.returncode == 0)

    cutoffs = (98, 99, 92, 101, 102, 86)
    fractions = (Fraction(1, 8), Fraction(1, 4), Fraction(1, 4), Fraction(1, 16),
                 Fraction(2, 128), Fraction(1, 128))
    checker.check('All finite estimates apply from exponent 102', max(cutoffs) == 102)
    checker.check('Combined mixed-even fraction', sum(fractions) == Fraction(91, 128))
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
