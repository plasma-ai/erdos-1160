"""Counts for orders 2^n q with |P_3|=2 and at least one normal Sylow subgroup."""

from functools import cache
from fractions import Fraction
from math import log2

from cohomology_12288 import higman_lower


@cache
def qbin(n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return qbin(n - 1, k - 1) + 2**k * qbin(n - 1, k)


def valuation(x, q):
    exponent = 0
    while x % q == 0:
        exponent += 1
        x //= q
    return exponent


def sylow_order(d, q):
    return q**sum(valuation((1 << i) - 1, q) for i in range(1, d + 1))


def kernel_count(d, w):
    dimensions = d * (d + 1) // 2
    if not 1 <= w <= dimensions:
        return 0
    total = (2**d - 1) * qbin(dimensions - 1, w - 1)
    for h in range(1, min(d, w) + 1):
        coefficients = (d - h) * h * (h + 1) // 2 + (h**3 - h) // 3
        powers = h * (h - 1) // 2 + d
        total += qbin(d, h) * 2**(coefficients + powers) * qbin(dimensions - h, w - h)
    return total * 2**(dimensions - w)


def count_at(k, q):
    total = 0
    for d in range(1, k):
        automorphism_factor = (2 if q == 3 else 4)**d + sylow_order(d, q)
        total += kernel_count(d, k - d) * automorphism_factor
    return total


def higman_exponent(m):
    return Fraction(2, 27) * m**3 - Fraction(4, 9) * m**2 + Fraction(2, 9) * m - 2


def check_tail():
    # The unbalanced excess divided by k decreases at k >= 28.
    assert -Fraction(28**2, 243) + Fraction(5 * 28, 72) + Fraction(7, 6) < 0
    assert -Fraction(2 * 28, 243) + Fraction(5, 72) < 0

    # Summing at most 2*m^3 profiles contributes at most 1 + m/2 bits.
    assert 40**6 < 2**40 and 41**6 < 2 * 40**6
    m = 40
    assert ((Fraction(2, 9) * m**2 - Fraction(16, 9) * m)
            - (Fraction(41, 8) * (m - 3) + 4 + Fraction(m, 2))) > 3
    assert Fraction(4, 9) * m > Fraction(16, 9) + Fraction(41, 8) + Fraction(1, 2)
    assert higman_exponent(40) > 1603
    assert Fraction(2, 9) * 40**2 - Fraction(8, 9) * 40 + Fraction(2, 9) > 0


def run():
    cache_counts = {q: [count_at(k, q) for k in range(38)] for q in (3, 5)}
    for m in range(21, 40):
        d = (2 * m + 1) // 3
        numerator, denominator = higman_lower(d, m - d)
        upper3 = sum(cache_counts[3][:m - 2])
        upper5 = sum(cache_counts[5][:m - 3])
        print(m, log2(upper3), log2(upper5), log2(numerator) - log2(denominator))
        assert 4 * (upper3 + upper5) * denominator < numerator
    assert sum(sum(v[:28]) for v in cache_counts.values()) < 2**1600
    check_tail()


if __name__ == '__main__':
    run()
