"""Bound nonsolvable groups of odd part 15 at exponents 25 through 32."""

from functools import cache
from math import log2

from cohomology_12288 import gl, higman_lower, prime_part

ORDER = 15 * 2**23


def quotient_floor(d, w, divisor=1):
    numerator, denominator = higman_lower(d, w)
    return numerator // (divisor * denominator)


KERNEL_CAPS = {
    20: 2**579,
    21: quotient_floor(15, 8),
    22: 2**770,
    23: quotient_floor(16, 9, 8),
    24: quotient_floor(17, 9, 128),
}


def elementary_rank_count(n, d):
    return 2**(n * d * (n - d) // 2)


@cache
def rank_counts(n):
    if n == 24:
        return {d: min(KERNEL_CAPS[n], elementary_rank_count(n, d))
                for d in range(1, n + 1)}
    prior = rank_counts(n - 1)
    counts = {1: 1, n: 1}
    for d in range(2, n):
        relators = d * (2 * n - 1 - d) // 2
        central = (prior[d] << relators) + prior[d - 1]
        counts[d] = min(central, elementary_rank_count(n, d))
    return counts


@cache
def extensions(n, relator_cost):
    if n == 0:
        return 1
    if n <= 24:
        exponent = (2 * n**2 + (4 * relator_cost + 1) * n + 15) // 4
        return KERNEL_CAPS.get(n, KERNEL_CAPS[20]) << exponent
    return sum((upper * prime_part(gl(d), 5))
               << (d * (n - d) + d * (d - 1) // 2 + relator_cost * n + 3)
               for d, upper in rank_counts(n).items())


def bound():
    return extensions(21, 1) + extensions(20, 3)


def cumulative_bound(m):
    return (sum(extensions(n, 1) for n in range(m - 5))
            + sum(extensions(n, 3) for n in range(m - 6)))


def main():
    upper = bound()
    if upper >= 2**925:
        raise AssertionError('The order 125829120 estimate exceeds 2^925')
    print('Order', ORDER, 'nonsolvable upper exponent', log2(upper))
    for m in range(25, 33):
        subtotal = cumulative_bound(m)
        lower = max(quotient_floor(d, m - d)
                    for d in range(2 * m // 3 - 2, 2 * m // 3 + 3))
        if 2**47 * subtotal >= lower:
            raise AssertionError(f'Odd-part 15 subtotal exceeds budget at m={m}')
        print('Exponent', m, 'cumulative gap', log2(lower) - log2(subtotal))


if __name__ == '__main__':
    main()
