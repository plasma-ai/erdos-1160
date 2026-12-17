"""Bound nonsolvable group counts for new orders in the m=22 comparison."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import factorial, log2, prod

from cohomology_12288 import higman_lower
from minimal_normal_65536 import factors, normal_kernel_bounds
from mixed_radical_m21 import QUOTIENTS as PREVIOUS_MIXED_QUOTIENTS
from nonsolvable_2097152 import marked_extension
from nonsolvable_2097152 import nonsolvable_bound as previous_bound
from screen_1048576 import group_bound
from simple_orders import simple_orders

LOW = 2**21
HIGH = 2**22
SIMPLE = tuple(row for row in simple_orders() if row[0] < 2**22)
POSSIBLE_ORDERS = {
    order
    for size, _ in SIMPLE
    for order in range((LOW // size + 1) * size, HIGH, size)
}


@cache
def socle_types(length):
    types = []
    for indices in combinations_with_replacement(range(len(SIMPLE)), length):
        order = prod(SIMPLE[i][0] for i in indices)
        if order < HIGH:
            outer = prod(SIMPLE[i][1] for i in indices)
            outer *= prod(factorial(m) for m in Counter(indices).values())
            types.append((order, outer))
    return types


def radical_free_counts():
    assert len(SIMPLE) == 78
    assert 60**4 > HIGH
    assert tuple(len(socle_types(k)) for k in (1, 2, 3)) == (78, 87, 8)
    assert sorted(socle_types(3)) == [
        (216000, 48), (604800, 16), (1296000, 32), (1693440, 16),
        (1814400, 24), (2376000, 16), (3628800, 16), (3931200, 16),
    ]
    counts = defaultdict(int)
    for length in (1, 2, 3):
        for order, outer in socle_types(length):
            for index in range(1, min(outer, (HIGH - 1) // order) + 1):
                if outer % index == 0:
                    counts[order * index] += outer**sum(factors(index).values())
    return counts


RADICAL_FREE = radical_free_counts()

# Each tuple gives the quotient order, multiplicity, relator count,
# and order of the marked generator, if a marking is used.
QUOTIENTS = {
    2457600: ((60, 1, 3, 3), (120, 1, 4, None)),
    2752512: ((168, 1, 4, 7), (336, 1, 4, 3)),
    2949120: PREVIOUS_MIXED_QUOTIENTS[1474560],
    3440640: ((60, 1, 3, 5), (120, 1, 4, 5), (168, 1, 4, 7), (336, 1, 4, 3)),
    3932160: ((60, 1, 3, 3), (120, 1, 4, 5)),
    4128768: PREVIOUS_MIXED_QUOTIENTS[2064384],
}


def generic_bound(order):
    return RADICAL_FREE.get(order, 0) + sum(normal_kernel_bounds(order, previous_bound))


def short_presentation_bound(order):
    assert all(order % socle != 0 for socle, _ in socle_types(2))
    computed = {
        size * index for size, outer in SIMPLE for index in range(1, outer + 1)
        if outer % index == 0 and order % (size * index) == 0
    }
    assert computed == {quotient for quotient, *_ in QUOTIENTS[order]}

    total = 0
    for quotient, copies, relators, marked in QUOTIENTS[order]:
        radical = order // quotient
        if marked is None:
            rank_cap = sum(factors(radical).values())
            upper = group_bound(radical) * radical**(2 * rank_cap + relators)
        else:
            upper = marked_extension(radical, marked, relators - 1)
        total += copies * upper
    return total


@cache
def nonsolvable_bound(order):
    assert 1 <= order < HIGH
    if order < LOW:
        return previous_bound(order)
    if order not in POSSIBLE_ORDERS:
        return 0
    if order in QUOTIENTS:
        return short_presentation_bound(order)
    return generic_bound(order)


def main():
    numerator, denominator = higman_lower(14, 8)
    assert len(POSSIBLE_ORDERS) == 47001
    print('Higman lower exponent', log2(numerator) - log2(denominator))
    print('Possible orders', len(POSSIBLE_ORDERS))
    generic = {n: generic_bound(n) for n in POSSIBLE_ORDERS}
    assert {n for n, upper in generic.items() if upper * denominator >= numerator} == set(QUOTIENTS)
    ordinary_sum = sum(upper for n, upper in generic.items() if n not in QUOTIENTS)
    assert ordinary_sum < 2**549
    total = sum(nonsolvable_bound(n) for n in POSSIBLE_ORDERS)
    assert total < 2**561
    assert 2**22 * total * denominator < numerator
    print('Aggregate exponent', log2(total))
    print('Subtotal without exceptions', log2(ordinary_sum))
    for order in sorted(QUOTIENTS):
        print('Exceptional estimate', order, log2(nonsolvable_bound(order)))


if __name__ == '__main__':
    main()
