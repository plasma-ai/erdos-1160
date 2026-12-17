"""Bound nonsolvable groups below powers of two at exponents 28 through 32."""

from fractions import Fraction
from functools import cache
from math import ceil, log2
from sys import argv

from cofactor_sixty_three import QUOTIENTS, extension_weight
from cohomology_12288 import higman_lower
from nonsolvable_cofactor_fifteen_m27 import KERNEL_CAPS, cumulative_bound, elementary_rank_count
from nonsolvable_cofactor_forty_five import extension_weights
import nonsolvable_large_shells_tighter as large
import nonsolvable_small_odd_shells as small

EXPONENT = 28
SHORT_ODD_PARTS = {15, 21, 45, 63}
NUMERATOR_27, DENOMINATOR_27 = higman_lower(17, 10)
ALL_KERNEL_CAPS = {**KERNEL_CAPS, 25: NUMERATOR_27 // (32 * DENOMINATOR_27)}


def kernel_count_cap(n):
    return ALL_KERNEL_CAPS[max(20, n)]


def kernel_count(n, d):
    return min(kernel_count_cap(n), elementary_rank_count(n, d))


def short_presentation_count(m, quotients):
    return len(quotients) + sum(
        kernel_count(n, d) * extension_weight(n, d, prime, odd, involutions, relators)
        for b, prime, odd, involutions, relators in quotients
        for n in range(1, m - b + 1) for d in range(1, n + 1)
    )


def mixed_45(m):
    return 10 + sum(
        count * weight * kernel_count(n, d)
        for n in range(1, m - 7) for d in range(1, n + 1)
        for b, count, weight in extension_weights(n, d) if n + b <= m
    )


def other_small_odd_parts(m, kernels):
    rows = {h: small.core_free_quotients(h)
            for h in range(15, small.MAX_ODD_PART + 1, 2) if h not in SHORT_ODD_PARTS}
    rows = {h: row for h, row in rows.items() if row}
    if len(small.RADICAL_FREE) != 62 or len(rows) != 55 or sum(map(len, rows.values())) != 254:
        raise AssertionError('Unexpected census for small nonsolvable odd parts')
    terms = []
    for h, row in rows.items():
        for a in range(2, m - h.bit_length() + 1):
            upper = small.fixed_sylow(a, h, row, kernels)
            if upper is not None:
                terms.append(upper)
    return 2**ceil(Fraction(small.summed(terms), small.BITS))


def large_odd_parts(m, kernels):
    if 2**84 >= 3**53 or 2**9 >= 5**4 or 2**59 >= 60**10:
        raise AssertionError('A logarithm lower bound fails')
    if large.MIN_SHELL != 11 or small.MAX_ODD_PART != 1023:
        raise AssertionError('The large and small shell boundaries do not meet')
    total = 0
    for b in range(large.MIN_SHELL, m - 1):
        for a in range(2, m - b + 1):
            absolute = 2**ceil(large.absolute_exponent(a, b))
            fixed = large.fixed_sylow_bound(a, b, large.kernel_exponent(a, kernels))
            total += min(absolute, fixed) << (b - 2)
    return total


@cache
def component_counts(m=EXPONENT):
    if not 28 <= m <= 32:
        raise AssertionError(f'The nonsolvable comparison does not cover exponent {m}')
    kernels = large.kernel_bounds()
    for n in range(1, m - 6):
        pure = kernel_count_cap(n)
        kernels[n] = min(large.kernel_exponent(n, kernels), (pure - 1).bit_length())
    quotient_21 = ((8, 7, 1, 1, 2), (9, 3, 1, 1, 3))
    return (
        (15, cumulative_bound(m)),
        (21, short_presentation_count(m, quotient_21)),
        (45, mixed_45(m)),
        (63, short_presentation_count(m, QUOTIENTS)),
        ('other odd parts below 1024', other_small_odd_parts(m, kernels)),
        ('odd parts above 1024', large_odd_parts(m, kernels)),
    )


def bound(m=EXPONENT):
    """Return an integer upper bound on the nonsolvable subtotal below 2^m."""
    components = component_counts(m)
    subtotal = sum(upper for _, upper in components)
    lower = max(Fraction(*higman_lower(d, m-d)) for d in range(1, m))
    if 32 * subtotal >= lower:
        raise AssertionError(f'The nonsolvable subtotal at exponent {m} exceeds its budget')
    if m == EXPONENT:
        exponents = (1044, 819, 1166, 1037, 1166, 1175)
        for (odd_part, upper), exponent in zip(components, exponents, strict=True):
            if upper > 2**exponent:
                raise AssertionError(f'The subtotal for {odd_part} exceeds 2^{exponent}')
        if subtotal >= 2**1175 or 2**114 * subtotal >= Fraction(*higman_lower(18, 10)):
            raise AssertionError('The exponent-28 nonsolvable subtotal exceeds its tighter budget')
    return subtotal


if __name__ == '__main__':
    for m in map(int, argv[1:] or [EXPONENT]):
        subtotal = bound(m)
        for odd_part, upper in component_counts(m):
            print('Exponent', m, 'odd part', odd_part, 'upper exponent', log2(upper))
        print('Exponent', m, 'nonsolvable subtotal exponent', log2(subtotal), flush=True)
