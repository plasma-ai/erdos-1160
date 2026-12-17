"""Absolute nonsolvable group counts for comparison exponents 33 through 48."""

from fractions import Fraction
from functools import cache
from math import ceil, log2
from sys import argv

from cofactor_sixty_three import QUOTIENTS, extension_weight
from cohomology_12288 import higman_lower
from nonsolvable_cofactor_fifteen_m27 import rank_counts
from nonsolvable_cofactor_forty_five import extension_weights
from nonsolvable_cofactor_twenty_one_small import read_ranks
from nonsolvable_large_shells_tighter import kernel_bounds
from nonsolvable_m28 import ALL_KERNEL_CAPS, large_odd_parts
from nonsolvable_small_odd_refinement import compare, higman_floor

FIRST = 33
LAST = 48
QUOTIENTS_15 = ((6, 5, 1, 1, 1), (7, 5, 1, 1, 3))
QUOTIENTS_21 = ((8, 7, 1, 1, 2), (9, 3, 1, 1, 3))


@cache
def numerical_inputs():
    ranks = read_ranks(LAST - 6)
    kernel_counts = {cell: 2**power for cell, power in ranks.items()}
    for n in range(1, 26):
        pure = ALL_KERNEL_CAPS[max(20, n)]
        for d in range(1, n + 1):
            kernel_counts[n, d] = min(kernel_counts[n, d], pure)
    for d, count in rank_counts(26).items():
        kernel_counts[26, d] = min(kernel_counts[26, d], count)
    quarters = {cell: 4 * power for cell, power in ranks.items()}
    other = {m: 2**ceil(Fraction(higman_floor(m)) - gap)
             for m, gap, _ in compare(quarters, FIRST, LAST)}
    if other.keys() != set(range(FIRST, LAST + 1)):
        raise AssertionError('The small odd-part comparison omits an exponent')
    return kernel_counts, other, kernel_bounds()


def named_odd_part(m, quotients, kernels):
    return len(quotients) + sum(
        kernels[n, d] * extension_weight(n, d, p, odd, involutions, relators)
        for b, p, odd, involutions, relators in quotients
        for n in range(1, m - b + 1) for d in range(1, n + 1)
    )


def components(m):
    if not FIRST <= m <= LAST:
        raise AssertionError(f'No nonsolvable comparison for exponent {m}')
    kernels, other, shell_kernels = numerical_inputs()
    odd_45 = 10 + sum(
        count * weight * kernels[n, d]
        for n in range(1, m - 7) for d in range(1, n + 1)
        for b, count, weight in extension_weights(n, d) if n + b <= m
    )
    return (
        named_odd_part(m, QUOTIENTS_15, kernels),
        named_odd_part(m, QUOTIENTS_21, kernels),
        odd_45,
        named_odd_part(m, QUOTIENTS, kernels),
        other[m],
        large_odd_parts(m, shell_kernels),
    )


def bound(m):
    """Return an integer upper bound on the nonsolvable subtotal below 2^m."""
    subtotal = sum(components(m))
    lower = max(Fraction(*higman_lower(d, m - d)) for d in range(1, m))
    if 256 * subtotal >= lower:
        raise AssertionError(f'The nonsolvable subtotal at exponent {m} exceeds H/256')
    return subtotal


if __name__ == '__main__':
    for m in map(int, argv[1:] or range(FIRST, LAST + 1)):
        print('Exponent', m, 'nonsolvable subtotal exponent', log2(bound(m)), flush=True)
