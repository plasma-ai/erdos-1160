"""Check the cumulative group-count comparison for exponents 33 through 48."""

from fractions import Fraction
from functools import cache

from cofactor_three_moving_frattini_42 import BITS, finite_terms, rank_table, summed
from cohomology_12288 import higman_lower
from cumulative_131072 import disjoint_family_limit
from cumulative_dyadic_49 import odd_exponents
from middle_solvable_rank_split import higman as higman_exponent
from nonsolvable_absolute_33 import bound as nonsolvable_bound
from odd_order_comparison import verify_polynomial_regions
from prime_odd_four_absolute_33 import bound as four_primes_early
from prime_odd_four_bridge import bounds as four_primes_late
from prime_square_twenty_five_bridge import bounds as twenty_five_bounds
from solvable_cofactor_27_uniform_lower import absolute_gaps


@cache
def comparators(m):
    d = max(range(1, m), key=lambda d: Fraction(*higman_lower(d, m - d)))
    higman = Fraction(*higman_lower(d, m - d))
    disjoint = Fraction(*disjoint_family_limit(d, m - d))
    return higman, disjoint


def main():
    verify_polynomial_regions()
    terms = finite_terms(rank_table(), relative_neither_minimum=12)
    twenty_fives = dict(twenty_five_bounds(33, 48))
    twenty_sevens = dict(absolute_gaps(48))
    late_primes = dict(four_primes_late(43, 48))

    # Common absolute mixed-order allowance for odd parts 9, 15, 17 through 31, and at least 33.
    other_mixed = (Fraction(1, 2**17) + Fraction(1, 1024) + Fraction(1, 2**194)
                   + Fraction(1, 2**90) + Fraction(7, 16))
    odd = Fraction(3, 1024)
    three_relative = Fraction(1, 255) + Fraction(1, 63)
    if Fraction(1, 16) + three_relative >= Fraction(1, 8):
        raise AssertionError('The disjoint odd-part-three budget is too large')

    three_early = comparators(32)[0]
    for m in range(33, 49):
        higman, disjoint = comparators(m)
        polynomial = higman_exponent(m)
        floor = polynomial.numerator // polynomial.denominator
        if disjoint <= 2**(floor + 1) or 256 * disjoint <= 255 * higman:
            raise AssertionError(f'The disjoint comparator is too small at m={m}')
        if max(odd_exponents(m)) >= polynomial - 10:
            raise AssertionError(f'The odd-order budget fails at m={m}')
        if 2**194 * twenty_fives[m] >= higman or twenty_sevens[m] <= 90:
            raise AssertionError(f'The prime-power odd-part budgets fail at m={m}')
        nonsolvable = nonsolvable_bound(m)
        primes = four_primes_early(m) if m <= 42 else late_primes[m]
        if 1024 * primes >= higman:
            raise AssertionError(f'The four-prime budget fails at m={m}')

        # The earlier source counts are absolute. Later sources use disjoint extension targets.
        if m <= 41:
            three_early += higman / 32
            if 16 * three_early >= higman:
                raise AssertionError(f'The absolute odd-part-three budget fails at m={m}')
            three_ratio = three_early / disjoint
        else:
            exponent = Fraction(summed([value for cutoff, value, _ in terms if cutoff <= m]), BITS)
            lower = (disjoint.numerator // disjoint.denominator).bit_length() - 1
            if exponent >= lower - 4:
                raise AssertionError(f'The finite odd-part-three budget fails at m={m}')
            three_ratio = Fraction(1, 8)

        absolute = (other_mixed + odd) * higman + nonsolvable + primes
        upper_ratio = Fraction(3, 2) * three_ratio + absolute / disjoint
        if upper_ratio >= 1:
            raise AssertionError(f'The cumulative comparison fails at m={m}')
        print('Exponent', m, 'upper fraction of the disjoint count', float(upper_ratio), flush=True)


if __name__ == '__main__':
    main()
