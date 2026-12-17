"""Bound the rank-ten and rank-eleven normal Sylow groups for m >= 30."""

from fractions import Fraction
from functools import cache
from math import log2
from unittest.mock import patch

import normal_rank_thirteen_m29 as recurrence
from ranks_seven_eight_1048576 import higman_parameters


@cache
def previous_rank_bounds(m, ranks):
    caches = (recurrence.branch_bounds, recurrence.central_lift_cost, recurrence.layer_lifts)
    for function in caches:
        function.cache_clear()
    try:
        with patch.object(recurrence, 'TARGET', m - 2):
            return {rank: recurrence.bound(rank) for rank in ranks}
    finally:
        for function in caches:
            function.cache_clear()


def bounds(m):
    return previous_rank_bounds(m, (10, 11))


def bound(m):
    return sum(bounds(m).values())


def higman_polynomial(m):
    return Fraction(2 * m**3, 27) - Fraction(4 * m**2, 9) + Fraction(2 * m, 9) - 2


def check_tail():
    if bound(40) >= 2**3766:
        raise AssertionError('The exponent-40 anchor exceeded the tail allowance')
    linear = Fraction(97, 9)
    quadratic = Fraction(31, 9)
    if higman_polynomial(40) - 3776 <= linear**2 / (4 * quadratic):
        raise AssertionError('The polynomial margin is insufficient')


if __name__ == '__main__':
    smallest = None
    for m in range(30, 53):
        numerator, denominator = higman_parameters(m)
        total = bound(m)
        if 1024 * total * denominator >= numerator:
            raise AssertionError(f'The rank-ten and rank-eleven subtotal exceeded its allowance at m={m}')
        margin = log2(numerator) - log2(denominator * total)
        smallest = min(smallest, (margin, m)) if smallest else (margin, m)
        print(m, [log2(value) for value in bounds(m).values()], margin, flush=True)
    check_tail()
    print('Least margin and exponent', smallest)
