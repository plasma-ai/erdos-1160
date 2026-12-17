"""Screen the explicit solvable composite orders at exponent 28."""

from contextlib import contextmanager
from fractions import Fraction
from functools import cache
from math import log2
from unittest.mock import patch

import composite_type_screen as types
import screen_16777216 as screen
from cohomology_12288 import higman_lower
from nonsolvable_134217728 import nonsolvable_bound
from prime_odd_parts_m28 import kernel_bound
from order_comparison_134217728 import dedicated_bounds
from solvable_composite_m25 import odd_parts
from solvable_composite_m27 import use_m27_bounds


EXPONENT = 28
LOW = 2**(EXPONENT - 1)
HIGH = 2**EXPONENT


def remaining_orders(lower):
    last_weight = Fraction((29**1000).bit_length() - 1, 1000)
    with patch.object(types, 'WEIGHTS', (*types.WEIGHTS, last_weight)):
        words = types.failing_types(EXPONENT, lower)
    orders = {
        odd << two
        for two, word in words
        for odd in odd_parts(word, (HIGH - 1) >> two)
        if odd << two > LOW
    }
    if len(words) != 280 or len(orders) != 725:
        raise AssertionError('The exponent-type screen was not reproduced')
    return orders


@contextmanager
def use_m28_bounds():
    with use_m27_bounds() as prior:
        previous_dedicated = cache(dedicated_bounds)

        @cache
        def quotient_bound(order):
            if order < LOW // 2:
                return prior(order)
            if not order < LOW or order.bit_count() == 1:
                raise AssertionError(f'Unexpected quotient order {order}')
            solvable = previous_dedicated().get(order)
            if solvable is None:
                solvable = screen.SCREEN.solvable_bound(order)
            return solvable + nonsolvable_bound(order)

        with patch.object(screen.SCREEN.previous, 'kernels', kernel_bound), patch.multiple(
            screen.SCREEN.OTHER_FITTING, kernels=kernel_bound, group_bound=quotient_bound,
        ):
            yield quotient_bound


def explicit_bounds(lower):
    orders = remaining_orders(lower)
    with use_m28_bounds():
        return {order: screen.SCREEN.solvable_bound(order) for order in sorted(orders)}


if __name__ == '__main__':
    lower = max(Fraction(*higman_lower(rank, EXPONENT - rank)) for rank in range(1, EXPONENT))
    estimates = explicit_bounds(lower)
    allowance = lower / 32
    ordinary = sum(count for count in estimates.values() if count < allowance)
    print('Ordinary subtotal', log2(ordinary), ordinary < allowance)
    for order, count in estimates.items():
        if count >= allowance:
            two = (order & -order).bit_length() - 1
            print('Exception', order, two, order >> two, log2(count))
