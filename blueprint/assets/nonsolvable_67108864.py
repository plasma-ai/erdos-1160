"""Bound nonsolvable group counts for new orders in the m=26 comparison."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import factorial, gcd, log2, prod

from cohomology_12288 import higman_lower
from fixed_radical_quotient import radical_quotient_bound
from minimal_normal_65536 import factors, normal_kernel_bounds
from nonsolvable_33554432 import PRESENTATION_ORDERS as PREVIOUS_PRESENTATION_ORDERS
from nonsolvable_33554432 import PREVIOUS_QUOTIENTS
from nonsolvable_33554432 import SIMPLE as PREVIOUS_SIMPLE
from nonsolvable_33554432 import extensions
from nonsolvable_33554432 import nonsolvable_bound as previous_bound
from simple_orders import simple_orders

LOW = 2**25
HIGH = 2**26
SIMPLE = tuple(row for row in simple_orders() if row[0] < 2**26)
POSSIBLE_ORDERS = {
    order
    for size, _ in SIMPLE
    for order in range((LOW // size + 1) * size, HIGH, size)
}


@cache
def socle_types(length):
    types = []
    for prefix in combinations_with_replacement(range(len(SIMPLE)), length - 1):
        size = prod(SIMPLE[i][0] for i in prefix)
        for last in range(prefix[-1] if prefix else 0, len(SIMPLE)):
            order = size * SIMPLE[last][0]
            if order >= HIGH:
                break
            indices = (*prefix, last)
            outer = prod(SIMPLE[i][1] for i in indices)
            outer *= prod(factorial(m) for m in Counter(indices).values())
            types.append((order, outer))
    return types


def radical_free_counts():
    if SIMPLE != tuple(sorted(SIMPLE, key=lambda item: item[0])) or 60**5 <= HIGH:
        raise AssertionError('The socle enumeration has incorrect input limits')
    if tuple(len(socle_types(k)) for k in (1, 2, 3, 4)) != (150, 286, 54, 2):
        raise AssertionError('Unexpected socle type counts')
    if socle_types(4) != [(12960000, 384), (36288000, 96)]:
        raise AssertionError('Unexpected four-factor socle types')
    counts = defaultdict(int)
    for length in (1, 2, 3, 4):
        for order, outer in socle_types(length):
            for index in range(1, min(outer, (HIGH - 1) // order) + 1):
                if outer % index == 0:
                    counts[order * index] += outer**sum(factors(index).values())
    return counts


RADICAL_FREE = radical_free_counts()

PRESENTATION_ORDERS = {2 * order for order in PREVIOUS_PRESENTATION_ORDERS}
REFINED_CAPS = {
    35389440: 846, 38535168: 824, 39321600: 955, 43253760: 825,
    44040192: 691, 47185920: 854, 49545216: 847, 51118080: 827,
    55050240: 957, 58982400: 848, 60555264: 826, 62914560: 885,
    66060288: 962, 66846720: 830,
}


def verify_simple_orders():
    new_linear = []
    for q in range(4, 513):
        factorization = factors(q)
        if len(factorization) == 1:
            divisor = gcd(2, q - 1)
            order = q * (q**2 - 1) // divisor
            if LOW < order < HIGH:
                new_linear.append((order, divisor * next(iter(factorization.values()))))
    new_other = [(42456960, 4), (42573600, 4), (44352000, 2), (50232960, 2)]
    if tuple(sorted(new_linear + new_other)) != SIMPLE[len(PREVIOUS_SIMPLE):]:
        raise AssertionError('Unexpected new simple groups')


def generic_bound(order):
    return RADICAL_FREE.get(order, 0) + sum(normal_kernel_bounds(order, previous_bound))


def short_presentation_bound(order):
    if any(order % size == 0 for size, _ in socle_types(2)):
        raise AssertionError(f'Order {order} admits a two-factor socle')
    presentations = PREVIOUS_QUOTIENTS[order // 4]
    if {size for size in RADICAL_FREE if order % size == 0} != {q for q, *_ in presentations}:
        raise AssertionError(f'Incomplete almost-simple quotient list for order {order}')
    return sum(copies * extensions(order // quotient, relators, marked)
               for quotient, copies, relators, marked in presentations)


def fixed_quotient_total(order):
    return sum(copies * radical_quotient_bound(order, size)
               for size, copies in RADICAL_FREE.items() if order % size == 0)


@cache
def nonsolvable_bound(order):
    assert 1 <= order < HIGH
    if order < LOW:
        return previous_bound(order)
    if order not in POSSIBLE_ORDERS:
        return 0
    if order in PRESENTATION_ORDERS:
        return short_presentation_bound(order)
    if order in REFINED_CAPS:
        return fixed_quotient_total(order)
    return generic_bound(order)


def main():
    numerator, denominator = higman_lower(17, 9)
    if numerator <= denominator * 2**1010:
        raise AssertionError('The Higman lower bound is below 2^1010')
    verify_simple_orders()
    print('Higman lower exponent', log2(numerator) - log2(denominator), flush=True)
    if len(POSSIBLE_ORDERS) != 752098:
        raise AssertionError(f'Unexpected count of possible orders: {len(POSSIBLE_ORDERS)}')
    print('Possible orders', len(POSSIBLE_ORDERS), flush=True)
    ordinary_sum = 0
    exceptions = set()
    for order in POSSIBLE_ORDERS:
        upper = generic_bound(order)
        if upper * denominator >= numerator:
            exceptions.add(order)
        if order not in REFINED_CAPS:
            ordinary_sum += upper
    if exceptions != REFINED_CAPS.keys():
        raise AssertionError(f'Unexpected nonsolvable exceptions: {sorted(exceptions)}')

    refined = {order: nonsolvable_bound(order) for order in REFINED_CAPS}
    for order, upper in refined.items():
        if upper >= 2**REFINED_CAPS[order]:
            raise AssertionError(f'The refined estimate for order {order} exceeded its bound')
        print('Refined estimate', order, log2(upper))
    total = ordinary_sum + sum(refined.values())
    if total >= 2**995 or 2**15 * total * denominator >= numerator:
        raise AssertionError('The nonsolvable subtotal exceeded its comparison bound')
    print('Subtotal without refinements', log2(ordinary_sum))
    print('Aggregate exponent', log2(total))


if __name__ == '__main__':
    main()
