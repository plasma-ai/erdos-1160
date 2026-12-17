"""Compare the nonsolvable groups of odd part 63 using six quotient types."""

from fractions import Fraction
from functools import cache

from nonsolvable_cofactor_twenty_one_small import (
    PRECISION, higman_floor, involution_weight, relative_weight,
    scaled_ceiling, sylow_order,
)
from nonsolvable_rank_input import read_ranks

MIN_EXPONENT = 9
MAX_EXPONENT = 103

# Ceiling log of the quotient order, marked prime, odd lifts, involution lifts,
# and relators still to determine after choosing the marked lifts.
QUOTIENTS = (
    (9, 7, 1, 1, 2),
    (9, 3, 2, 1, 4),
    (10, 3, 2, 1, 4),
    (10, 3, 2, 1, 4),
    (10, 3, 2, 2, 8),
    (11, 3, 2, 2, 8),
)


@cache
def extension_weight(n, d, prime, odd, involutions, relators):
    w = n - d
    exponent = involutions * (d * w - d) + relators * n
    return (sylow_order(d, prime)**odd * involution_weight(d)**involutions) << exponent


def cumulative_bound(m, ranks):
    lower = 2**higman_floor(m)
    total = scaled_ceiling(len(QUOTIENTS), lower)
    for b, *extension_data in QUOTIENTS:
        for n in range(1, m - b + 1):
            for d in range(1, n + 1):
                extension = extension_weight(n, d, *extension_data)
                absolute = scaled_ceiling(extension << ranks[n, d], lower)
                relative = relative_weight(n, d, b, extension)
                total += min(absolute, relative) if relative is not None else absolute
    return total


def main():
    ranks = read_ranks(MAX_EXPONENT - min(row[0] for row in QUOTIENTS))
    worst = (0, 0)
    for m in range(MIN_EXPONENT, MAX_EXPONENT + 1):
        total = cumulative_bound(m, ranks)
        if total >= 2**(PRECISION - 8):
            raise AssertionError(f'The odd-part 63 bound fails at m={m}')
        worst = max(worst, (total, m))
    print(f'Maximum ratio bound for m={MIN_EXPONENT}..{MAX_EXPONENT} is '
          f'{Fraction(worst[0], 2**PRECISION)} at m={worst[1]}')


if __name__ == '__main__':
    main()
