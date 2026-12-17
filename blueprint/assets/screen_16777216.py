"""Screen the new solvable orders at m=24 with the m=23 tables."""

from contextlib import contextmanager
from functools import cache
from heapq import heappush, heapreplace
from math import log2
from sys import argv
from unittest.mock import patch

import screen_8388608 as previous
from cohomology_12288 import higman_lower
from nonsolvable_8388608 import nonsolvable_bound
from order_12582912 import kernel_rank_bounds
from order_comparison_8388608 import dedicated_bounds


LIMIT = 2**24
LOW = LIMIT // 2
SCREEN = previous.SCREEN


@cache
def kernels(exponent, rank):
    if exponent == 22:
        return kernel_rank_bounds()[rank]
    return previous.kernels(exponent, rank)


@cache
def prior_dedicated():
    return dedicated_bounds()


@cache
def group_bound(order):
    assert order < LOW
    if order == LOW // 2:
        return sum(kernel_rank_bounds().values())
    if order < LOW // 2:
        return previous.group_bound(order)
    upper = prior_dedicated().get(order)
    if upper is None:
        upper = SCREEN.solvable_bound(order)
    return upper + nonsolvable_bound(order)


@contextmanager
def use_m24_bounds():
    with patch.object(SCREEN.previous, 'kernels', kernels), patch.multiple(
        SCREEN.OTHER_FITTING, kernels=kernels, group_bound=group_bound,
    ):
        yield


def screen(start=LOW + 2, stop=LIMIT, step=2):
    numerator, denominator = higman_lower(15, 9)
    failures = []
    largest = []
    subtotal = 0
    with use_m24_bounds():
        prior_dedicated()
        for order in range(start, stop, step):
            upper = SCREEN.solvable_bound(order)
            if upper * denominator >= numerator:
                failures.append((upper, order))
                exponent = (order & -order).bit_length() - 1
                print('Exception', order, exponent, order >> exponent, log2(upper), flush=True)
            else:
                subtotal += upper
            if len(largest) < 12:
                heappush(largest, (upper, order))
            elif (upper, order) > largest[0]:
                heapreplace(largest, (upper, order))
    return failures, sorted(largest, reverse=True), subtotal


def main():
    numerator, denominator = higman_lower(15, 9)
    print('Higman lower exponent', log2(numerator) - log2(denominator), flush=True)
    start, stop, step = map(int, argv[1:]) if len(argv) > 1 else (LOW + 2, LIMIT, 2)
    failures, largest, subtotal = screen(start, stop, step)
    print('Screened orders', len(range(start, stop, step)), flush=True)
    print('Exception count', len(failures), flush=True)
    print('Largest bounds', [(order, round(log2(upper), 9)) for upper, order in largest], flush=True)
    print('Generic passing subtotal', subtotal, log2(subtotal), flush=True)


if __name__ == '__main__':
    main()
