"""Compute the complete nonsolvable subtotal for comparison exponents 43 to 64."""

from fractions import Fraction as F
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import cofactor_sixty_three as cofactor_63
import nonsolvable_cofactor_forty_five as cofactor_45
import nonsolvable_cofactor_twenty_one_small as marked
import nonsolvable_large_shells_tighter as large
import nonsolvable_small_odd_refinement as refined
import nonsolvable_small_odd_shells as small

FIRST = 43
LAST = 64


def rank_rows(source, assets):
    with TemporaryDirectory() as directory:
        executable = Path(directory) / 'nonsolvable_ranks'
        run(['c++', '-std=c++17', '-O3', '-Werror', '-I', str(assets),
             str(source), '-o', str(executable)], check=True)
        maximum = LAST - 6
        result = run([str(executable), str(maximum)], capture_output=True, text=True, check=True)
    ranks = {(n,d): quarter_bits for n,d,quarter_bits in
             (map(int, line.split()) for line in result.stdout.splitlines())}
    expected = {(n,d) for n in range(1, maximum+1) for d in range(1,n+1)}
    if ranks.keys() != expected:
        raise AssertionError('The proof needs a bound for every kernel rank')
    return ranks


def ratio_45(m, ranks):
    lower = 2**marked.higman_floor(m)
    total = marked.scaled_ceiling(10, lower)
    for n in range(1, m-7):
        for d in range(1, n+1):
            for b, count, weight in cofactor_45.extension_weights(n,d):
                if n + b > m:
                    continue
                absolute = marked.scaled_ceiling(weight << ranks[n,d], lower)
                relative = marked.relative_weight(n,d,b,weight)
                total += count * (min(absolute,relative) if relative is not None else absolute)
    return total


def main():
    assets = Path(__file__).resolve().parent
    generator = assets / 'nonsolvable_cofactor_twenty_one_ranks.cpp'
    quarters = rank_rows(generator, assets)
    ranks = {cell: (value+3)//4 for cell,value in quarters.items()}

    large.main()
    cofactor_45.table_comparison(assets / 'unweighted_finite_kernels.tsv')
    refined_gaps = {m: gap for m,gap,_ in refined.compare(quarters, FIRST, 48)}
    base_gaps = {m: F(small.higman_floor(m))-F(narrow, small.BITS)
                 for m,_,narrow in small.cumulative_bounds(small.kernel_bounds(), quarters, 47, LAST)}

    for m in range(FIRST, LAST+1):
        odd_15 = marked.cumulative_bound(m, ((6,5,1),(7,5,3)), ranks)
        odd_21 = marked.cumulative_bound(m, ((8,7,2),(9,3,3)), ranks)
        odd_63 = cofactor_63.cumulative_bound(m, ranks)
        if max(odd_15, odd_21, odd_63) >= 2**(marked.PRECISION-8):
            raise AssertionError(f'A marked odd-part bound exceeds its budget at m={m}')
        if m < 53 and ratio_45(m, ranks) >= 2**(marked.PRECISION-10):
            raise AssertionError(f'The odd-part 45 bound exceeds its budget at m={m}')
        if max(refined_gaps.get(m, 0), base_gaps.get(m, 0)) <= 7:
            raise AssertionError(f'The other small odd parts exceed their budget at m={m}')

    fractions = (F(1,256), F(1,256), F(1,1024), F(1,256), F(1,128), F(1,256))
    if sum(fractions) != F(25,1024):
        raise AssertionError('The partition fractions do not give the claimed subtotal')
    print('Complete nonsolvable subtotal below 25/1024 for 43 <= m <= 64')


if __name__ == '__main__':
    main()
