"""Check the finite group-count estimates for odd part three and m >= 98."""

from fractions import Fraction
from math import ceil
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import sys

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser

import s3_class_two_intermediate
from solvable_cofactors_9_15 import higman
from strict_high_finite import verify


KERNEL_CUTOFF = 95


def read_table(path):
    return dict(tuple(map(int, line.split()[:2])) for line in path.read_text().splitlines())


def check_lower_kernels(checker, table):
    bits = []
    for n in range(KERNEL_CUTOFF):
        crude = Fraction(n**3, 8) + n.bit_length()
        unweighted = min(crude, Fraction(table[n], 4)) if n in table else crude
        bits.append(ceil(unweighted + Fraction(n**2, 2) + 13))
    checker.check('Upper bound on individual small-kernel contributions', max(bits) == 64296)
    checker.check('Number of small-kernel terms', 2 * len(bits) < 2**8)
    upper = max(bits) + 8
    checker.check('Small-kernel Higman gap at m=98', higman(98) - upper == Fraction(31462, 27))
    checker.check('Small-kernel cumulative fraction', higman(98) - upper > 6)


def check_finite_profiles(checker, table):
    stage = Path(__file__).resolve().parent
    baseline = Path(s3_class_two_intermediate.__file__).resolve().parent
    checks = (
        (stage / 'low_rank_strict_finite_both.cpp', ('95', '264')),
        (stage / 'cofactor_three_low_saturated_depth.cpp', ('95', '264')),
        (stage / 's3_high_rank_bridge_95.cpp', ()),
        (baseline / 's3_intermediate_finite.cpp', ()),
        (stage / 'unweighted_finite_kernels.cpp', ('19', '94')),
    )
    with TemporaryDirectory() as directory:
        for source, arguments in checks:
            verifier = Path(directory) / source.stem
            run(['c++', '-std=c++17', '-O3', '-Werror', str(source), '-o', str(verifier)], check=True)
            if source.stem == 'unweighted_finite_kernels':
                output = run([str(verifier), *arguments], check=True, capture_output=True, text=True)
                rows = dict(tuple(map(int, line.split()[:2])) for line in output.stdout.splitlines())
                checker.check('Exact quarter-bit bounds for small kernels', rows == {n: table[n] for n in range(19, 95)})
            else:
                run([str(verifier), *arguments], check=True)
    profiles, worst = verify(95, 264)
    checker.check('Finite high-rank strictly nonsaturated profiles', profiles > 0 and worst[:2] == (90, 95))


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    table = read_table(Path(__file__).with_name('unweighted_finite_kernels.tsv'))
    check_lower_kernels(checker, table)
    check_finite_profiles(checker, table)
    n = KERNEL_CUTOFF
    rank = 60
    checker.check('Requisite rank in the normal relative comparison', rank - 1 < Fraction(5 * n, 8) < rank)
    checker.check('Normal relative action fraction', -Fraction(2 * rank, 5) + Fraction(61, 4) < -8)
    checker.check('Normal relative cyclic fraction', -Fraction(4 * rank, 5) + Fraction(45, 4) < -9)
    checker.check('Normal relative elementary fraction', Fraction(rank + 1, 2 ** (rank - 7)) < Fraction(1, 128))
    checker.check('Normal and neither-normal abelian contributions', all(
        Fraction(v) < higman(n + j) - n for v, j in ((2 * n + 1, 2), (Fraction(n**2, 2) + n + 13, 3))
    ))
    fraction = Fraction(9, 2 ** (n - 1)) + Fraction(2, 2**50) + Fraction(4, 63) + Fraction(1, 32) + Fraction(1, 64)
    checker.check('Cumulative cofactor-three fraction', fraction < Fraction(1, 8))
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
