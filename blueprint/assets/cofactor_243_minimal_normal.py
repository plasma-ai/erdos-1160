"""Compare the group count at order 243 * 2**13 with order 2**21."""

from math import log2

from cohomology_12288 import higman_lower
from minimal_normal_65536 import extension_factor, factors, solvable_bound
from order_comparison_32768 import largest_order_bound


ORDER = 243 * 2**13
QUOTIENT = ORDER // 3**4


def bound():
    total = 0
    for prime, exponent in factors(ORDER).items():
        for rank in range(1, exponent + 1):
            quotient = ORDER // prime**rank
            quotient_bound = solvable_bound(quotient)
            if quotient == QUOTIENT:
                quotient_bound = min(quotient_bound, largest_order_bound())
            total += quotient_bound * extension_factor(quotient, prime, rank)
    return total


if __name__ == '__main__':
    upper = bound()
    numerator, denominator = higman_lower(13, 8)
    assert largest_order_bound() == 34518752534790295323993442027888724716089057226
    assert upper < 2**492
    assert 2**492 * denominator < numerator
    print('Group count upper bound', upper, 'log2', log2(upper))
    print('Higman lower bound log2', log2(numerator) - log2(denominator))
