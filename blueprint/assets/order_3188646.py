"""Bound the index-two extensions of groups of order 3^13."""

from math import log2

from cohomology_12288 import gl, higman_lower, prime_part


def prime_power_times_two(prime, exponent):
    return sum(
        prime**(exponent * rank * (exponent - rank) // 2)
        * prime_part(gl(rank, prime), 2)
        for rank in range(1, exponent + 1)
    )


def bound():
    return prime_power_times_two(3, 13)


if __name__ == '__main__':
    numerator, denominator = higman_lower(14, 8)
    upper = bound()
    assert upper < 2**455
    assert upper * denominator < numerator
    print('Order 3188646 upper bound', upper, log2(upper))
