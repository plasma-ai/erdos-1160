"""Bounds nonsolvable group counts up to order 131071."""
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import log2

from cohomology_12288 import gl, higman_lower, prime_part
from minimal_normal_65536 import factors, normal_kernel_bounds
from nonsolvable_65536 import nonsolvable_bound as previous_bound
from other_32768 import group_bound, simple_extension
from simple_orders import simple_orders


SIMPLE_TYPES = tuple(row for row in simple_orders() if row[0] < 2**17)
LIMIT = 131071


def radical_free_counts():
    socles = list(SIMPLE_TYPES)
    for i, j in combinations_with_replacement(range(len(SIMPLE_TYPES)), 2):
        order_i, outer_i = SIMPLE_TYPES[i]
        order_j, outer_j = SIMPLE_TYPES[j]
        if order_i * order_j <= LIMIT:
            socles.append((order_i * order_j, outer_i * outer_j * (2 if i == j else 1)))
    counts = defaultdict(int)
    for order, outer in socles:
        for index in range(1, min(outer, LIMIT // order) + 1):
            if outer % index == 0:
                counts[order * index] += outer**sum(factors(index).values())
    return counts


RADICAL_FREE = radical_free_counts()


def presentation_bound(radical, generators, relations, marked_prime=None):
    types = factors(radical)
    rank_cap = sum(types.values())
    count = group_bound(radical)
    if marked_prime is None:
        return count * radical**(rank_cap * generators + relations)
    assert marked_prime not in types and len(types) <= 2 and 2 in types
    action = prime_part(gl(types[2]), marked_prime)
    if len(types) == 2:
        odd_prime, = set(types) - {2}
        assert types[odd_prime] == 1
        action *= prime_part(odd_prime - 1, marked_prime)
    return count * action * radical**(rank_cap * (generators - 1) + relations - 1)


def a5_and_s5(order):
    return (presentation_bound(order // 60, 2, 3, 5)
            + presentation_bound(order // 120, 2, 5, 5))


def l27_and_pgl27(order):
    return (presentation_bound(order // 168, 2, 4)
            + presentation_bound(order // 336, 2, 4))


def a6_extensions(order):
    return sum(copies * presentation_bound(order // (360 * index), 2, 5)
               for index, copies in ((1, 1), (2, 3), (4, 1)))


@cache
def nonsolvable_bound(order):
    if order < 65536:
        return previous_bound(order)
    if order == 122880:
        return simple_extension(order // 60, 3, 2) + simple_extension(order // 120, 5, 4)
    if order == 86016:
        return l27_and_pgl27(order)
    if order == 92160:
        return a5_and_s5(order) + a6_extensions(order)
    if order == 107520:
        return a5_and_s5(order) + l27_and_pgl27(order)
    if order == 129024:
        return l27_and_pgl27(order) + presentation_bound(order // 504, 2, 4)
    return RADICAL_FREE.get(order, 0) + sum(normal_kernel_bounds(order, nonsolvable_bound))


if __name__ == '__main__':
    numerator, denominator = higman_lower(11, 6)
    print('Higman lower bits', log2(numerator) - log2(denominator))
    results = sorted(((nonsolvable_bound(n), n) for n in range(65537, LIMIT + 1)), reverse=True)
    print('Largest estimates', [(n, round(log2(value), 5)) for value, n in results[:15]])
    assert results[0][0] < 2**232
