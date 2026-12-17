"""Check the finite comparison before the uniform rank 12 and 13 tail."""

from functools import cache
from math import log2

from cohomology_12288 import higman_lower
from normal_rank_thirteen_m30 import bound
from rank_four_pencil_m28 import extension_exponent
from rank_six_65536 import profiles


RANKS = (12, 13)
DIRECT_CUTOFF = 39
TAIL_CUTOFF = 50


@cache
def central_quotient_cost(rank, order):
    return max(
        extension_exponent(order, rank, derived, group_class, first)
        for derived in range(order - rank + 1)
        for group_class, first in profiles(order, rank, derived)
    )


def check(exponent, uppers):
    rank = (2 * exponent - 1) // 3
    numerator, denominator = higman_lower(rank, exponent - rank)
    subtotal = sum(uppers)
    if 256 * subtotal * denominator >= numerator:
        raise AssertionError(f'Ranks twelve and thirteen exceeded the comparison at {exponent}')
    print(exponent, tuple(log2(upper) for upper in uppers), subtotal * denominator / numerator,
          flush=True)


def main():
    for exponent in range(30, DIRECT_CUTOFF + 1):
        uppers = tuple(bound(rank, exponent - 2) for rank in RANKS)
        check(exponent, uppers)
    for exponent in range(DIRECT_CUTOFF, TAIL_CUTOFF):
        uppers = tuple(upper * 2**central_quotient_cost(rank, exponent - 2)
                       for upper, rank in zip(uppers, RANKS, strict=True))
        check(exponent + 1, uppers)


if __name__ == '__main__':
    main()
