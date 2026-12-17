"""Verify a cumulative comparison for all orders with odd part 27."""

from fractions import Fraction
from functools import cache
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import cofactors_9_15_repaired_finite as ordinary
from cofactor_27_outer_census import bounds
from cohomology_12288 import higman_lower, inversion_pairs, order_three_actions


FIRST = 28
LAST = 65
FRACTION_EXPONENT = 21


def equivariant_ranks(limit):
    assets = Path(ordinary.__file__).resolve().parent
    with TemporaryDirectory() as directory:
        generator = Path(directory) / 'ranks'
        run(['c++', '-std=c++17', '-O3', '-Werror',
             str(assets / 'equivariant_tower_rank_dp.cpp'), '-o', str(generator)], check=True)
        rows = run([str(generator), '20', str(limit)], check=True,
                   capture_output=True, text=True).stdout
    ranks = {}
    for line in rows.splitlines():
        exponent, rank, quarter_bits = map(int, line.split())
        ranks[exponent, rank] = Fraction(quarter_bits, 4)
    if ranks.keys() != {(n,d) for n in range(20,limit+1) for d in range(1,n+1)}:
        raise AssertionError('The equivariant generator did not provide all rank bounds')
    return ranks


def kernel_counts(limit):
    rank_bounds = ordinary.rank_table(limit)
    for key, exponent in equivariant_ranks(limit).items():
        rank_bounds[key] = min(rank_bounds[key], exponent)

    @cache
    def upper(exponent, rank):
        elementary = Fraction(exponent * rank * (exponent - rank), 2)
        estimate = min(elementary, rank_bounds.get((exponent, rank), elementary))
        return 1 << -(-estimate.numerator // estimate.denominator)

    return upper


def three_quotient_upper(a, kernels):
    normal = sum(
        kernels(a,d) * (2**d + order_three_actions(d))
        for d in range(1,a+1)
    )
    n = a-1
    neither_normal = sum(
        kernels(n,d) * order_three_actions(d)
        * max(inversion_pairs(n,d,moving) for moving in range(1,d//2+1))
        for d in range(2,n+1)
    )
    return normal+neither_normal


def verify():
    kernels = kernel_counts(LAST-5)
    cumulative = 5  # The five groups of odd order 27.
    certificates = {}
    for a in range(1,LAST-4):
        cumulative += sum(bounds(a, kernels, lambda: three_quotient_upper(a, kernels)))
        m = a+5
        if m < FIRST:
            continue
        lower = max(Fraction(*higman_lower(d,m-d)) for d in range(1,m))
        if (cumulative * lower.denominator << FRACTION_EXPONENT) >= lower.numerator:
            raise AssertionError(f'Odd part 27 exceeds its cumulative allowance at m={m}')
        certificates[m] = cumulative
        print(f'm={m}: verified cumulative odd-part-27 count below H/2^{FRACTION_EXPONENT}', flush=True)
    return certificates


if __name__ == '__main__':
    verify()
