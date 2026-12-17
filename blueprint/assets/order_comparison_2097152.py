"""Verify the new group orders at m=21."""

from fractions import Fraction
from math import log2
from unittest.mock import patch

from cofactor_243_minimal_normal import bound as bound_243
from cohomology_12288 import higman_lower
from cofactors_5_9_27 import bounds as small_cofactor_bounds
from cofactors_15_45 import bounds as two_prime_bounds
from cofactors_63_81_m21 import solvable_63, solvable_81
from nonsolvable_2097152 import POSSIBLE_ORDERS, nonsolvable_bound
from odd_order_comparison import B, L, ceil_fraction, exponent_words, solvable_upper
from order_1572864 import bound as bound_1572864
from other_32768 import nontrivial, solvable_bound as fitting_bound
from screen_1048576 import prior_screen
from screen_2097152 import group_bound, kernels

LIMIT = 2097152


def odd_upper(m=21):
    primes = (3, 5, 7, 11, 13, 17, 19, 23)
    lower = tuple(Fraction((p**1000).bit_length() - 1, 1000) for p in primes)
    assert sum(lower) > m
    peak = 0
    for exponents, residual in exponent_words(m, lower):
        for j in range(1, len(exponents)):
            weights = list(lower[:len(exponents)])
            weights[0] += Fraction(1, 1000)
            weights[j] += residual / exponents[j]
            peak = max(peak, solvable_upper(exponents, weights))

    mixed_with_three = peak * 2**m
    mixed_without_three = 2**ceil_fraction(B * m**3 + Fraction(5 * m, 2))
    prime_powers = 2**ceil_fraction(Fraction(m**3, 8) / L**2 + Fraction(m, 2) + m / L)
    return mixed_with_three + mixed_without_three + prime_powers + 2**m


def even_bounds():
    numerator, denominator = higman_lower(13, 8)
    exceptions = set()
    largest = (0, 0)
    solvable = 0
    with patch.object(prior_screen.previous, 'kernels', kernels), patch.multiple(
        prior_screen.OTHER_FITTING, kernels=kernels, group_bound=group_bound,
    ):
        dedicated = small_cofactor_bounds(kernels)
        dedicated.update(two_prime_bounds(kernels))
        dedicated.update({
            1327104: solvable_81(fitting_bound, nontrivial, group_bound),
            1572864: bound_1572864(),
            1990656: bound_243(),
            2064384: solvable_63(fitting_bound, nontrivial),
        })
        for order in range(LIMIT // 2 + 2, LIMIT, 2):
            generic = prior_screen.solvable_bound(order)
            if generic * denominator >= numerator:
                exceptions.add(order)
            upper = min(generic, dedicated.get(order, generic))
            solvable += upper
            largest = max(largest, (upper + nonsolvable_bound(order), order))
    assert exceptions == set(dedicated)
    return solvable, largest, dedicated


def upper_half_sum():
    numerator, denominator = higman_lower(13, 8)
    solvable, (largest, order), dedicated = even_bounds()
    nonsolvable = sum(nonsolvable_bound(n) for n in POSSIBLE_ORDERS)
    odd = odd_upper()
    assert nonsolvable < 2**474
    assert odd < 2**486
    total = solvable + nonsolvable + odd
    assert total < 2**495
    assert total * denominator < numerator

    print('Largest even-order bound at order', order, log2(largest))
    for order, upper in sorted(dedicated.items()):
        print('Dedicated solvable bound at order', order, log2(upper))
    print('Solvable, nonsolvable and odd subtotal exponents',
          log2(solvable), log2(nonsolvable), log2(odd))
    print('Upper-half sum bound', total, log2(total))
    return total


if __name__ == '__main__':
    upper_half_sum()
