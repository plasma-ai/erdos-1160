"""Verify absolute counts for the four small prime odd parts from m=43."""

from math import log2

from middle_solvable_rank_split import higman
from solvable_odd_parts_at_least_33 import BITS, tables


def bounds(first, last):
    _, ranks = tables(last - 3)
    additions = [0] * (last + 1)
    for n in range(last - 2):
        for d in range(1, n + 1) if n else (0,):
            ceiling = (ranks[n, d] + BITS - 1) // BITS
            width = n - d
            weights = (2*d + 3, (d*d + 1)//2 + d*width + 15,
                       (3*d*d + 3)//4 + d*width + 14)
            for shift, weight in enumerate(weights, 3):
                if n + shift <= last:
                    additions[n + shift] += 2**(ceiling + weight)

    total = 0
    for m, added in enumerate(additions):
        total += added
        if m >= first:
            yield m, total


def main():
    for m, upper in bounds(43, 64):
        lower = higman(m)
        if 1024 * upper >= 2**(lower.numerator // lower.denominator):
            raise AssertionError(f'The cumulative prime odd-part count exceeded 2^J/1024 at m={m}')
        print(m, 'bit margin', float(lower) - log2(upper), flush=True)


if __name__ == '__main__':
    main()
