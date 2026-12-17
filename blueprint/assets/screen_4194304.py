"""Find the generic solvable comparison exceptions at m=22."""

from contextlib import contextmanager
from functools import cache
from heapq import heappush, heapreplace
from math import log2
from sys import argv
from unittest.mock import patch

import screen_2097152 as previous
from cofactor_243_minimal_normal import bound as bound_243
from cohomology_12288 import higman_lower
from cofactors_5_9_27 import bounds as small_cofactors
from cofactors_15_45 import bounds as two_prime_cofactors
from cofactors_63_81_m21 import solvable_63, solvable_81
from nonsolvable_2097152 import nonsolvable_bound
from order_1572864 import bound as bound_1572864, kernel_rank_bounds as ranks_at_19
from order_3145728 import kernel_rank_bounds as ranks_at_20
from other_32768 import nontrivial, solvable_bound as fitting_bound

LIMIT = 2**22
LOW = LIMIT // 2
SCREEN = previous.prior.prior_screen


@cache
def kernels(exponent, rank):
    if exponent == 19:
        return ranks_at_19()[rank]
    if exponent == 20:
        return ranks_at_20()[rank]
    return previous.kernels(exponent, rank)


@cache
def prior_dedicated():
    result = small_cofactors(previous.kernels)
    result.update(two_prime_cofactors(previous.kernels))
    result.update({
        1327104: solvable_81(fitting_bound, nontrivial, previous.group_bound),
        1572864: bound_1572864(),
        1990656: bound_243(),
        2064384: solvable_63(fitting_bound, nontrivial),
    })
    return result


@cache
def group_bound(order):
    assert order < LOW
    if order == LOW // 2:
        return sum(kernels(20, rank) for rank in range(1, 21))
    if order < LOW // 2:
        return previous.group_bound(order)
    upper = prior_dedicated().get(order)
    if upper is None:
        upper = SCREEN.solvable_bound(order)
    return upper + nonsolvable_bound(order)


@contextmanager
def use_m22_bounds():
    with patch.object(SCREEN.previous, 'kernels', kernels), patch.multiple(
        SCREEN.OTHER_FITTING, kernels=kernels, group_bound=group_bound,
    ):
        yield


def screen(start=LOW + 2, stop=LIMIT, step=2):
    numerator, denominator = higman_lower(14, 8)
    failures = []
    largest = []
    subtotal = 0
    with use_m22_bounds():
        dedicated = prior_dedicated()
        assert len(dedicated) == 9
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
    numerator, denominator = higman_lower(14, 8)
    print('Higman lower exponent', log2(numerator) - log2(denominator), flush=True)
    start, stop, step = map(int, argv[1:]) if len(argv) > 1 else (LOW + 2, LIMIT, 2)
    failures, largest, subtotal = screen(start, stop, step)
    print('Screened orders', len(range(start, stop, step)), flush=True)
    print('Exception count', len(failures), flush=True)
    print('Largest bounds', [(n, round(log2(v), 9)) for v, n in largest], flush=True)
    print('Generic passing subtotal', subtotal, log2(subtotal), flush=True)


if __name__ == '__main__':
    main()
