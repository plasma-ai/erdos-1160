"""Screen the new composite odd parts at comparison exponent 26."""

from contextlib import contextmanager
from fractions import Fraction
from functools import cache
from math import log2
from unittest.mock import patch

import screen_16777216 as previous
from cohomology_12288 import higman_lower
from composite_type_screen import failing_types
from nonsolvable_33554432 import nonsolvable_bound
from prime_odd_parts_m26 import kernel_bound
from order_comparison_33554432 import dedicated_bounds
from solvable_composite_m25 import odd_parts, use_m25_bounds


EXPONENT = 26
LOW = 2**(EXPONENT - 1)
HIGH = 2**EXPONENT
previous_dedicated = cache(dedicated_bounds)


def remaining_orders(lower):
    return {
        odd << two
        for two, word in failing_types(EXPONENT, lower)
        for odd in odd_parts(word, (HIGH - 1) >> two)
        if odd << two > LOW
    }


@contextmanager
def use_m26_bounds():
    with use_m25_bounds() as prior:
        dedicated = previous_dedicated()

        @cache
        def quotient_bound(order):
            if order < LOW // 2:
                return prior(order)
            if not order < LOW or order.bit_count() == 1:
                raise AssertionError(f'Unexpected quotient order {order}')
            solvable = dedicated.get(order)
            if solvable is None:
                solvable = previous.SCREEN.solvable_bound(order)
            return solvable + nonsolvable_bound(order)

        with patch.object(previous.SCREEN.previous, 'kernels', kernel_bound), patch.multiple(
            previous.SCREEN.OTHER_FITTING, kernels=kernel_bound, group_bound=quotient_bound,
        ):
            yield quotient_bound


def explicit_bounds(lower):
    orders = remaining_orders(lower)
    with use_m26_bounds():
        return {order: previous.SCREEN.solvable_bound(order) for order in sorted(orders)}


def main():
    lower = max(Fraction(*higman_lower(d, EXPONENT - d)) for d in range(1, EXPONENT))
    counts = explicit_bounds(lower)
    if len(counts) != 592:
        raise AssertionError('Unexpected number of explicit mixed orders')
    allowance = lower / 32
    exceptions = {order: count for order, count in counts.items() if count >= allowance}
    ordinary = sum(count for order, count in counts.items() if order not in exceptions)
    print('Explicit orders', len(counts))
    print('Ordinary subtotal exponent', log2(ordinary))
    print('Ordinary subtotal below H/32', ordinary < allowance)
    for order, count in sorted(exceptions.items(), key=lambda item: -item[1]):
        two = (order & -order).bit_length() - 1
        print('Exception', order, two, order >> two, log2(count))


if __name__ == '__main__':
    main()
