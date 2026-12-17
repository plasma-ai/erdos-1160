"""Screen smaller odd-part 21 shells using exact rank weights."""

from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path


PRECISION = 80


@cache
def gl(d):
    return prod(2**d - 2**i for i in range(d))


@cache
def gaussian(d, k):
    return prod(2**d - 2**i for i in range(k)) // gl(k)


def higman_floor(m):
    values = [gaussian(d * (d + 1) // 2, m - d) // gl(d)
              for d in range(2 * m // 3 - 2, 2 * m // 3 + 3)]
    return max(values).bit_length() - 1


@cache
def sylow_order(d, p):
    order = gl(d)
    p_part = 1
    while order % p == 0:
        p_part *= p
        order //= p
    return p_part


@cache
def involution_weight(d):
    # The summand is the exact number of square-zero maps times 2^(d-k).
    return sum(gaussian(d, k) * prod(2**(d-k) - 2**i for i in range(k)) * 2**(d-k)
               for k in range(d // 2 + 1))


def scaled_ceiling(numerator, denominator):
    return ((numerator << PRECISION) + denominator - 1) // denominator


@cache
def relative_weight(n, d, b, extension):
    w = n - d
    dimension = d * (d + 1) // 2
    if dimension < 2 * w + b:
        return None
    numerator = extension * gl(d) * gaussian(w + b, b)
    denominator = gaussian(dimension - w, b)
    return scaled_ceiling(numerator, denominator)


def read_ranks(upper):
    ranks = {(n, d): (n*d*(n-d)+1)//2
             for n in range(1, 20) for d in range(1, n+1)}
    table = Path(__file__).with_name('equivariant_tower_rank_dp_20_98.tsv')
    for line in table.read_text().splitlines():
        n, d, quarter_bits = map(int, line.split())
        if n <= upper:
            ranks[n, d] = (quarter_bits + 3) // 4
    if ranks.keys() != {(n, d) for n in range(1, upper + 1) for d in range(1, n + 1)}:
        raise AssertionError('The rank table does not cover all cofactor twenty-one kernels')
    return ranks


def cumulative_bound(m, quotients, ranks):
    lower = 2**higman_floor(m)
    total = scaled_ceiling(2, lower)
    for b, prime, relator_cost in quotients:
        for n in range(1, m - b + 1):
            for d in range(1, n + 1):
                w = n - d
                extension = sylow_order(d, prime) * involution_weight(d)
                extension <<= d * w + relator_cost * n - d
                absolute = scaled_ceiling(extension << ranks[n, d], lower)
                relative = relative_weight(n, d, b, extension)
                total += min(absolute, relative) if relative is not None else absolute
    return total


def main():
    ranks = read_ranks(77)
    quotients = ((8, 7, 2), (9, 3, 3))
    worst = (0, 0)
    for m in range(8, 86):
        total = cumulative_bound(m, quotients, ranks)
        if total >= 2**(PRECISION - 8):
            raise AssertionError(f'The odd-part 21 bound fails at m={m}')
        worst = max(worst, (total, m))
    print(f'Maximum ratio bound for m=8..85 is {Fraction(worst[0], 2**PRECISION)} at m={worst[1]}')


if __name__ == '__main__':
    main()
