"""Absolute bounds for four prime odd parts at exponents 33 through 42."""

from fractions import Fraction
from functools import cache

from cohomology_12288 import higman_lower
from solvable_odd_parts_at_least_33 import BITS, tables

FIRST = 33
LAST = 42


@cache
def higman(m):
    return max(Fraction(*higman_lower(d, m - d)) for d in range(1, m))


@cache
def counts():
    _, ranks = tables(LAST - 3)
    additions = [0] * (LAST + 1)
    for n in range(LAST - 2):
        old_upper = int(higman(n + 2)) if n >= 26 else None
        for d in range(1, n + 1) if n else (0,):
            count = 2**((ranks[n, d] + BITS - 1) // BITS)
            if old_upper is not None:
                count = min(count, old_upper)
            w = n - d
            weights = (2*d + 3, (d*d + 1)//2 + d*w + 15,
                       (3*d*d + 3)//4 + d*w + 14)
            for shift, weight in enumerate(weights, 3):
                if n + shift <= LAST:
                    additions[n + shift] += count << weight
    return {m: sum(additions[:m + 1]) for m in range(FIRST, LAST + 1)}


def bound(m):
    """Return an integer upper bound on the four prime odd-part counts."""
    upper = counts()[m]
    if 2**22 * upper >= higman(m):
        raise AssertionError(f'The four prime odd parts exceed H/2^22 at m={m}')
    return upper


if __name__ == '__main__':
    for m in range(FIRST, LAST + 1):
        bound(m)
        print('Four prime odd parts below H/2^22 at exponent', m)
