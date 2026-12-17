"""Rebuild both rank tables for the finite transition comparisons."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import cohomology_12288
from cofactor_three_m25 import sylow_weight
from cofactor_three_m27 import normal_sylow_bounds as bounds_at_25
from cofactor_three_m28 import normal_sylow_bounds as bounds_at_26
from prime_odd_parts_m27 import kernel_bound


ROOT = Path(__file__).resolve().parent
ASSETS = Path(cohomology_12288.__file__).resolve().parent


def verify_small():
    rows = []
    for n in range(1, 27):
        for d in range(1, n + 1):
            if n <= 24:
                upper = kernel_bound(n, d)
            elif n == 25:
                upper = bounds_at_25()[d]
            else:
                upper, remainder = divmod(bounds_at_26()[d], sylow_weight(d))
                if remainder:
                    raise ArithmeticError(f'The rank-{d} weight does not divide its bound')
            if upper < 1:
                raise ArithmeticError(f'Nonpositive upper count at {(n, d)}')
            rows.append(f'{n} {d} {(upper - 1).bit_length()}')
    saved = ROOT / 'small_kernel_rank_ceiling_1_26.tsv'
    if saved.read_text() != '\n'.join(rows) + '\n':
        raise ArithmeticError('The small-kernel rank ceilings differ from the stored table')
    print(f'Reproduced {len(rows)} small-kernel rank ceilings.')


def verify_defined():
    source = ASSETS / 'ordinary_depth_defined_rank_bounds.cpp'
    with TemporaryDirectory() as directory:
        verifier = Path(directory) / 'defined_ranks'
        run(['c++', '-std=c++17', '-O3', '-Werror', str(source), '-o', str(verifier)], check=True)
        rows = run([str(verifier), '19', '63'], check=True, capture_output=True, text=True).stdout
    saved = ROOT / 'ordinary_defined_ranks_19_63.tsv'
    if saved.read_text() != rows:
        raise ArithmeticError('The defining-commutator rows differ from the stored table')
    print(f'Reproduced {len(rows.splitlines())} defining-commutator rank ceilings.')


def main():
    verify_small()
    verify_defined()


if __name__ == '__main__':
    main()
