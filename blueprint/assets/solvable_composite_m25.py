"""Bound the new solvable orders of composite odd part at m=25."""

from contextlib import contextmanager
from fractions import Fraction
from functools import cache
from math import isqrt, log2
from unittest.mock import patch

import nonsolvable_16777216
import order_comparison_16777216
import screen_16777216 as previous
from cohomology_12288 import higman_lower
from composite_type_screen import failing_types


COMPARISON = 25
LOW = 2**(COMPARISON - 1)
HIGH = 2**COMPARISON


def integer_root(value, exponent):
    low, high = 0, value + 1
    while high - low > 1:
        middle = (low + high) // 2
        if middle**exponent <= value:
            low = middle
        else:
            high = middle
    return low


@cache
def is_prime(value):
    return value >= 2 and all(value % divisor for divisor in range(2, isqrt(value) + 1))


def odd_parts(exponents, limit, previous_prime=1):
    if not exponents:
        yield 1
        return
    exponent, *remaining = exponents
    largest_prime = integer_root(limit // 3**sum(remaining), exponent)
    for prime in range(max(3, previous_prime + 2), largest_prime + 1, 2):
        if is_prime(prime):
            power = prime**exponent
            for suffix in odd_parts(remaining, limit // power, prime):
                yield power * suffix


def remaining_orders(lower):
    orders = set()
    for a, exponents in failing_types(COMPARISON, lower):
        for odd in odd_parts(exponents, (HIGH - 1) >> a):
            order = odd << a
            if order > LOW:
                orders.add(order)
    return sorted(orders)


@contextmanager
def use_m25_bounds():
    dedicated = order_comparison_16777216.dedicated_bounds()

    @cache
    def group_bound(order):
        if order < LOW // 2:
            return previous.group_bound(order)
        if not order < LOW or order.bit_count() == 1:
            raise AssertionError(f'Unexpected quotient order {order}')
        upper = dedicated.get(order)
        if upper is None:
            upper = previous.SCREEN.solvable_bound(order)
        return upper + nonsolvable_16777216.nonsolvable_bound(order)

    with patch.object(previous.SCREEN.previous, 'kernels', previous.kernels), patch.multiple(
        previous.SCREEN.OTHER_FITTING, kernels=previous.kernels, group_bound=group_bound,
    ):
        yield group_bound


def explicit_bounds(lower):
    remaining = remaining_orders(lower)
    with use_m25_bounds():
        return {order: previous.SCREEN.solvable_bound(order) for order in remaining}


def main():
    lower = max(Fraction(*higman_lower(d, COMPARISON - d)) for d in range(1, COMPARISON))
    explicit = explicit_bounds(lower)
    print('Explicit orders after exponent-type screen', len(explicit), flush=True)
    upper_budget = lower / 32
    candidates = sorted(((count, order) for order, count in explicit.items()), reverse=True)
    failures = []
    subtotal = 0
    for count, order in candidates:
        if count < upper_budget:
            subtotal += count
        else:
            failures.append((count, order))
    print('Passing explicit subtotal exponent', log2(subtotal), flush=True)
    print('Generic failures', len(failures))
    for count, order in failures:
        two = (order & -order).bit_length() - 1
        print(order, two, order >> two, round(log2(count), 9))


if __name__ == '__main__':
    main()
