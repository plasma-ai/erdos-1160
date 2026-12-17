"""Check the finite dyadic and odd-order budgets for cumulative comparisons."""

from collections import defaultdict
from fractions import Fraction as F
from math import ceil
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from cohomology_12288 import higman_lower
from middle_solvable_rank_split import BITS, summed
import nonsolvable_middle_shells as existing
from odd_order_comparison import L, M, leading

FIRST = 49
LAST = 330
BERNSTEIN_CAP = F(106119869, 1978032000)


def generate_rank_exponents(source, lower, upper, executable):
    run(['c++', '-std=c++17', '-O3', '-Werror', str(source), '-o', str(executable)], check=True)
    result = run([str(executable), str(lower), str(upper)], capture_output=True, text=True,
                 check=True)
    ranks = defaultdict(dict)
    for row in result.stdout.splitlines():
        n, d, quarters, *_ = map(int, row.split())
        ranks[n][d] = quarters * (BITS // 4)
    expected = {(n,d) for n in range(lower, upper+1) for d in range(1,n+1)}
    if {(n,d) for n in ranks for d in ranks[n]} != expected:
        raise AssertionError('The rank generator omits a comparison rank')
    return {n: F(summed(row.values()), BITS) for n, row in ranks.items()}


def finite_kernel_exponents(assets):
    upper = existing.kernel_bounds()
    for row in (assets / 'unweighted_map_depth_finite_kernels.tsv').read_text().splitlines():
        n, quarter_bits, *_ = map(int, row.split())
        upper[n] = min(upper[n], F(quarter_bits, 4))
    return upper


def odd_exponents(m):
    if not 0 < M/m <= F(1, 5):
        raise AssertionError('The small odd-order cubic region is out of range')
    return (max(leading(M/m), BERNSTEIN_CAP) * m**3 + F(5*m, 2),
            F(m**3, 8) / L**2 + F(m, 2) + m/L,
            F(m))


def lower_exponent(m):
    polynomial = existing.higman(m)
    if m >= 55:
        return polynomial
    floor = max((numerator // denominator).bit_length() - 1
                for numerator, denominator in
                (higman_lower(d, m-d) for d in range(2*m//3-2, 2*m//3+3)))
    return max(polynomial, floor)


def main():
    sources = Path(__file__).resolve().parent
    assets = Path(existing.__file__).resolve().parent
    upper = finite_kernel_exponents(assets)
    with TemporaryDirectory() as directory:
        executable = Path(directory) / 'rank_bounds'
        refinements = generate_rank_exponents(sources / 'adjacent_joint_metadata.cpp',
                                               FIRST-2, 67, executable)
        refinements.update(generate_rank_exponents(assets / 'ordinary_depth_defined_rank_bounds.cpp',
                                                   68, 91, executable))
    for n, exponent in refinements.items():
        upper[n] = min(upper[n], exponent)

    dyadic_gaps = []
    odd_gaps = []
    for m in range(FIRST, LAST + 1):
        lower = lower_exponent(m)
        most_recent = ceil(BITS * upper[m-1])
        older = ceil(BITS * upper[m-2]) + BITS * (m-1).bit_length()
        dyadic = lower - F(summed((most_recent, older)), BITS)
        odd = lower - max(odd_exponents(m))
        if dyadic <= 6 or odd <= 10:
            raise AssertionError(f'A cumulative budget fails at exponent {m}')
        dyadic_gaps.append((dyadic, m))
        odd_gaps.append((odd, m))

    if min(dyadic_gaps) != (F(109, 16), 49):
        raise AssertionError('The least dyadic gap differs from 109/16 at exponent 49')

    dyadic_budget = F(1, 64)
    odd_budget = F(3, 2**10)
    for mixed in (F(5,8), F(87,128), F(91,128)):
        if mixed + dyadic_budget + odd_budget >= 1:
            raise AssertionError('The aggregate cumulative budget is too large')
    print('Least smaller dyadic exponent gap', *min(dyadic_gaps))
    print('Least odd family exponent gap', *min(odd_gaps))
    print('Smaller dyadic and odd-order budgets passed for exponents 49 through 330')


if __name__ == '__main__':
    main()
