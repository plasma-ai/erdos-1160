"""Check the cofactor-three comparisons for kernel exponents 57 through 94."""

from fractions import Fraction
from math import ceil
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser
from run_local_computation import python_command


def higman(n):
    return Fraction(2 * n**3, 27) - Fraction(4 * n**2, 9) + Fraction(2 * n, 9) - 2


def check_profiles(checker, base):
    sources = base
    with TemporaryDirectory() as directory:
        for name in ('low_rank_strict_deep_both', 'cofactor_three_low_saturated_depth',
                     'cofactor_three_middle_saturated_depth'):
            verifier = Path(directory) / name
            run(['c++', '-std=c++17', '-O3', '-Werror', str(sources / f'{name}.cpp'), '-o', str(verifier)], check=True)
            run([str(verifier), '57', '94'], check=True)
    run(python_command(sources / 'strict_high_smaller.py', '57', '94'), check=True)
    checker.check('Strict, saturated and bridge profiles for n=57..94', True)


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    base = Path(__file__).resolve().parent
    check_profiles(checker, base)
    table_path = base / 'unweighted_finite_kernels.tsv'
    rows = dict(tuple(map(int, line.split()[:2])) for line in table_path.read_text().splitlines())
    cutoff = 57
    small = []
    for n in range(cutoff):
        crude = Fraction(n**3, 8) + n.bit_length()
        upper = min(crude, Fraction(rows[n], 4)) if n in rows else crude
        small.append(ceil(upper + Fraction(n**2, 2) + 13))
    peak = max(small)
    checker.check('Smallest finite-kernel maximum', peak <= 15499)
    checker.check('Number of small-kernel terms', 2 * cutoff < 2**7)
    checker.check('Small-kernel comparator gap', higman(62) - peak - 7 >= Fraction(12184, 27))
    checker.check('Abelian normal contribution', 2 * cutoff + 1 < higman(cutoff + 2) - cutoff)
    checker.check('Abelian neither-normal contribution', Fraction(cutoff**2, 2) + cutoff + 13 < higman(cutoff + 3) - cutoff)
    rank = 40
    checker.check('Higher-rank normal kernel cutoff', 3 * (rank - 1) < 2 * cutoff + 5 <= 3 * rank)
    normal_fraction = Fraction(1, 192) + Fraction(1, 2**(rank - 13)) + Fraction(rank + 1, 2**(rank - 7))
    checker.check('Normal relative comparison', normal_fraction < Fraction(1, 32))
    total = Fraction(10, 2**(cutoff - 1)) + Fraction(2, 2**50) + Fraction(4, 63) + Fraction(1, 32) + Fraction(1, 64)
    checker.check('Cumulative cofactor-three fraction for m >= 62', total < Fraction(1, 8))
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
