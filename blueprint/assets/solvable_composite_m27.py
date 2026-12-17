"""Apply the updated Fitting estimates to the m=27 explicit orders."""

from contextlib import contextmanager
from fractions import Fraction
from functools import cache
from math import log2
from unittest.mock import patch

import screen_16777216 as screen
from cohomology_12288 import higman_lower
from composite_type_survey import remaining_orders
from nonsolvable_67108864 import nonsolvable_bound
from prime_odd_parts_m27 import kernel_bound
from order_comparison_67108864 import dedicated_bounds
from solvable_composite_m26 import use_m26_bounds


EXPONENT = 27
LOW = 2**(EXPONENT - 1)


@contextmanager
def use_m27_bounds():
    with use_m26_bounds() as prior:
        @cache
        def previous_dedicated():
            return dedicated_bounds()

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


def explicit_bounds():
    types, orders = remaining_orders()
    if len(types) != 251 or len(orders) != 620:
        raise AssertionError('The numerical order screen was not reproduced')
    with use_m27_bounds():
        return {order: screen.SCREEN.solvable_bound(order) for order in sorted(orders)}


def main():
    lower = max(Fraction(*higman_lower(rank, EXPONENT - rank)) for rank in range(1, EXPONENT))
    allowance = lower / 32
    estimates = explicit_bounds()
    ordinary = sum(count for count in estimates.values() if count < allowance)
    print('Ordinary subtotal', log2(ordinary), ordinary < allowance)
    for order, count in estimates.items():
        if count >= allowance:
            two = (order & -order).bit_length() - 1
            print('Exception', order, two, order >> two, log2(count))


if __name__ == '__main__':
    main()
