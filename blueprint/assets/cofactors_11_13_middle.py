"""Verify a cumulative comparison for orders with odd part 11 or 13."""

from fractions import Fraction
from functools import cache
from math import ceil, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from unittest.mock import patch

import cofactors_9_15_repaired_finite as ordinary
import normal_low_ranks_m27
from cohomology_12288 import gaussian, gl, higman_lower, order_three_actions, prime_part


FIRST = 29
LAST = 65
ODD_DEGREES = {11: 10, 13: 12}
BUDGET_EXPONENT = 23


def block_multiplicities(dimension, largest):
    if largest == 1:
        yield (dimension,)
        return
    for count in range(dimension // largest + 1):
        for earlier in block_multiplicities(dimension - count * largest, largest - 1):
            yield (*earlier, count)


@cache
def weighted_fixed_maps(dimension, largest):
    """Sum over unipotent maps, weighted by the size of the fixed space."""
    total = 0
    for multiplicities in block_multiplicities(dimension, largest):
        columns = [sum(multiplicities[j:]) for j in range(largest)]
        radical_dimension = sum(c*c for c in columns) - sum(k*k for k in multiplicities)
        centralizer = (1 << radical_dimension) * prod(gl(k) for k in multiplicities)
        total += (gl(dimension) // centralizer) << columns[0]
    return total


@cache
def moving_maps(multiplicity, degree, quotient_order):
    return gl(multiplicity, 2**degree) // gl(multiplicity, 2**(degree // quotient_order))


@cache
def neither_normal_weight(n, rank, q, quotient_order):
    degree = ODD_DEGREES[q]
    frattini_exponent = n - rank
    maximum = 0
    for multiplicity in range(1, rank // degree + 1):
        fixed_rank = rank - degree * multiplicity
        fixed = weighted_fixed_maps(fixed_rank, quotient_order)
        moving = moving_maps(multiplicity, degree, quotient_order)
        lifts = (fixed_rank + multiplicity + 1) * frattini_exponent
        maximum = max(maximum, (fixed * moving) << lifts)
    return prime_part(gl(rank), q) * maximum


def order_upper(a, q, kernels):
    two_part = prime_part(q - 1, 2)
    normal = sum(kernels(a, rank) * (two_part**rank + prime_part(gl(rank), q))
                 for rank in range(1, a + 1))
    neither_normal = 0
    for j in range(1, min(two_part.bit_length() - 1, a) + 1):
        n = a - j
        neither_normal += sum(kernels(n, rank) * neither_normal_weight(n, rank, q, 1 << j)
                              for rank in range(ODD_DEGREES[q], n + 1))
    return normal + neither_normal


def kernel_counts(limit):
    ranks = ordinary.rank_table(limit)
    source = Path(ordinary.__file__).with_name('equivariant_tower_rank_dp.cpp')
    with TemporaryDirectory() as directory:
        verifier = Path(directory) / 'equivariant_ranks'
        run(['c++', '-std=c++17', '-O3', '-Werror', str(source), '-o', str(verifier)], check=True)
        output = run([str(verifier), '20', str(limit)], check=True,
                     capture_output=True, text=True).stdout
    equivariant = {}
    for line in output.splitlines():
        exponent, rank, quarter_bits = map(int, line.split())
        equivariant[exponent, rank] = Fraction(quarter_bits, 4)
    if equivariant.keys() != {(n, d) for n in range(20, limit + 1) for d in range(1, n + 1)}:
        raise AssertionError('The equivariant rank bounds are incomplete')
    for key, exponent in equivariant.items():
        ranks[key] = min(ranks[key], exponent)

    @cache
    def upper(exponent, rank):
        elementary = Fraction(exponent * rank * (exponent - rank), 2)
        return 1 << ceil(min(elementary, ranks.get((exponent, rank), elementary)))

    return upper


@cache
def refined_low_ranks(exponent):
    normal_low_ranks_m27.bounds.cache_clear()
    try:
        with patch.object(normal_low_ranks_m27, 'TARGET', exponent):
            weighted_counts = normal_low_ranks_m27.bounds()
    finally:
        normal_low_ranks_m27.bounds.cache_clear()
    result = {}
    for rank, weighted in weighted_counts.items():
        count, remainder = divmod(weighted, 2**rank + order_three_actions(rank))
        if remainder:
            raise AssertionError('A rank bound does not have the stated Sylow weight')
        result[rank] = count
    if set(result) != set(range(1, 10)):
        raise AssertionError('The refined rank census must cover ranks one through nine')
    return result


def with_refinements(kernel_upper):
    @cache
    def upper(exponent, rank):
        generic = kernel_upper(exponent, rank)
        if exponent in (25, 26) and 1 <= rank <= 9:
            return min(generic, refined_low_ranks(exponent)[rank])
        return generic

    return upper


def verify(kernels=None, first=FIRST, last=LAST):
    for q, degree in ODD_DEGREES.items():
        if pow(2, degree, q) != 1 or any(pow(2, k, q) == 1 for k in range(1, degree)):
            raise AssertionError('Wrong moving degree')
        if degree % prime_part(q - 1, 2):
            raise AssertionError('Wrong finite-field fixed degree')

    for dimension in range(last - 3):
        alternative = sum(gaussian(dimension, k) * gaussian(dimension-k, k)
                          * gl(k) * 2**(dimension-k) for k in range(dimension//2 + 1))
        if alternative != weighted_fixed_maps(dimension, 2):
            raise AssertionError('Fixed involution counts do not agree')

    if kernels is None:
        kernels = kernel_counts(last - 4)
    kernels = with_refinements(kernels)
    cumulative = 2  # A cyclic group for each prime when a=0.
    certificates = {}
    least_gap = None
    for a in range(1, last - 3):
        cumulative += sum(order_upper(a, q, kernels) for q in ODD_DEGREES)
        m = a + 4
        if m < first:
            continue
        lower = max(Fraction(*higman_lower(d, m-d)) for d in range(1, m))
        denominator = cumulative * lower.denominator
        if (denominator << BUDGET_EXPONENT) >= lower.numerator:
            raise AssertionError(f'Odd parts 11 and 13 exceed the allowance at m={m}')
        gap = (lower.numerator // denominator).bit_length() - 1
        if least_gap is None or (gap, m) < least_gap:
            least_gap = gap, m
        certificates[m] = cumulative

    if len(certificates) != last - first + 1:
        raise AssertionError('The exponent range was not covered')
    print('Number of cumulative comparisons:', len(certificates))
    print('Minimum integral gap and exponent:', *least_gap)
    return certificates


if __name__ == '__main__':
    verify()
