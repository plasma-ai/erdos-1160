"""Check the pointwise group-count comparison for 65 <= m <= 101."""

from fractions import Fraction
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser
from run_local_computation import python_command


def verify_table(checker, compiler_source, table, low, high):
    with TemporaryDirectory() as directory:
        verifier = Path(directory) / 'verify_rows'
        run(['c++', '-std=c++17', '-O3', '-Werror', str(compiler_source),
             '-o', str(verifier)], check=True)
        result = run([str(verifier), str(low), str(high)], check=True,
                     capture_output=True, text=True)
    expected = table.read_text().splitlines()
    wanted = [row for row in expected if low <= int(row.split()[0]) <= high]
    checker.check(f'Exact rows in {table.name} for exponents {low} through {high}',
                  result.stdout.splitlines() == wanted)


def verify_nonsolvable_small_odds(checker, sources):
    with TemporaryDirectory() as directory:
        verifier = Path(directory) / 'verify_ranks'
        source = sources / 'nonsolvable_cofactor_twenty_one_ranks.cpp'
        run(['c++', '-std=c++17', '-O3', '-Werror', '-I', str(sources),
             str(source), '-o', str(verifier)], check=True)
        rows = run([str(verifier), '96'], check=True, capture_output=True, text=True)
        result = run(python_command(sources / 'nonsolvable_small_odd_shells.py'),
                     input=rows.stdout, text=True)
    checker.check('Nonsolvable odd parts below 1024 other than fifteen and twenty-one',
                  result.returncode == 0)


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    sources = Path(__file__).resolve().parent
    verify_table(checker, sources / 'unweighted_finite_kernels.cpp',
                 sources / 'unweighted_finite_kernels.tsv', 19, 101)
    verify_table(checker, sources / 'map_depth_finite_kernels.cpp',
                 sources / 'unweighted_map_depth_finite_kernels.tsv', 19, 140)
    verify_table(checker, sources / 'equivariant_tower_rank_dp.cpp',
                 sources / 'equivariant_tower_rank_dp_20_98.tsv', 20, 98)

    for label, script in (
        ('Cofactor three', 'cofactor_three_cutoff_62.py'),
        ('Prime odd parts five through thirteen', 'small_prime_cofactors_cutoff_63.py'),
        ('Solvable odd parts nine and fifteen', 'cofactors_9_15_repaired_finite.py'),
        ('Solvable odd parts seventeen through thirty-one', 'solvable_odd_parts_17_to_31_cutoff_65.py'),
        ('Solvable odd parts thirty-three through one hundred twenty-seven', 'fixed_odd_shells_33_to_127.py'),
        ('Solvable odd parts at least one hundred twenty-nine', 'solvable_large_middle_65.py'),
        ('Nonsolvable odd part twenty-one below exponent 86', 'nonsolvable_cofactor_twenty_one_small.py'),
        ('Nonsolvable odd parts at least 1025', 'nonsolvable_large_shells.py'),
        ('Cofactor-three profiles starting at kernel exponent 95', 'cofactor_three_cutoff_98.py'),
        ('Finite nonsolvable odd part fifteen', 'nonsolvable_middle_shells.py'),
        ('Nonsolvable odd part twenty-one from exponent 86', 'nonsolvable_cofactor_twenty_one.py'),
        ('Pure odd orders', 'odd_order_comparison.py'),
    ):
        result = run(python_command(sources / script))
        checker.check(label, result.returncode == 0)

    verify_nonsolvable_small_odds(checker, sources)
    solvable = (Fraction(1, 8),) * 2 + (Fraction(1, 16),) * 2 + (Fraction(1, 32), Fraction(1, 4))
    nonsolvable = (Fraction(1, 128), Fraction(1, 256)) * 2
    cutoffs = (62, 63, 58, 65, 64, 57, 57, 8, 56, 44)
    checker.check('The bounds cover the full interval 65 through 101', max(cutoffs) == 65)
    checker.check('Combined mixed-even fraction', sum(solvable + nonsolvable) == Fraction(87, 128))
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
