"""Count nonsolvable groups through order 262143."""

from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import log2

from cohomology_12288 import higman_lower
from minimal_normal_65536 import factors, normal_kernel_bounds
from nonsolvable_131072 import (
    a5_and_s5, a6_extensions, l27_and_pgl27, presentation_bound,
)
from nonsolvable_131072 import nonsolvable_bound as previous_bound
from other_32768 import simple_extension
from simple_orders import simple_orders


SIMPLE = tuple(row for row in simple_orders() if row[0] < 2**18)
LIMIT = 262143


def radical_free_counts():
    socles = list(SIMPLE)
    for i, j in combinations_with_replacement(range(len(SIMPLE)), 2):
        order_i, outer_i = SIMPLE[i]
        order_j, outer_j = SIMPLE[j]
        if order_i * order_j <= LIMIT:
            socles.append((order_i * order_j, outer_i * outer_j * (2 if i == j else 1)))
    counts = defaultdict(int)
    for order, outer in socles:
        for index in range(1, min(outer, LIMIT // order) + 1):
            if outer % index == 0:
                counts[order * index] += outer**sum(factors(index).values())
    counts[216000] += 1
    return counts


RADICAL_FREE = radical_free_counts()


def verify_exceptional_quotients():
    expected = {
        172032: {168, 336},
        184320: {60, 120, 360, 720, 1440},
        215040: {60, 120, 168, 336},
        245760: {60, 120},
        258048: {168, 336, 504},
    }
    for order, quotients in expected.items():
        assert all(order % (first * second) != 0
                   for (first, _), (second, _) in combinations_with_replacement(SIMPLE, 2))
        recorded = {size * index for size, outer in SIMPLE for index in range(1, outer + 1)
                    if outer % index == 0 and order % (size * index) == 0}
        assert recorded == quotients


@cache
def nonsolvable_bound(order):
    if order < 131072:
        return previous_bound(order)
    if order == 172032:
        return (simple_extension(order // 168, 7, 3)
                + simple_extension(order // 336, 3, 3))
    if order == 184320:
        return a5_and_s5(order) + a6_extensions(order)
    if order == 215040:
        return a5_and_s5(order) + l27_and_pgl27(order)
    if order == 245760:
        return (simple_extension(order // 60, 3, 2)
                + simple_extension(order // 120, 5, 4))
    if order == 258048:
        return l27_and_pgl27(order) + presentation_bound(order // 504, 2, 4)
    return RADICAL_FREE.get(order, 0) + sum(normal_kernel_bounds(order, nonsolvable_bound))


if __name__ == '__main__':
    verify_exceptional_quotients()
    numerator, denominator = higman_lower(11, 7)
    print('Higman lower bits', log2(numerator) - log2(denominator))
    results = sorted(((nonsolvable_bound(n), n) for n in range(131073, LIMIT + 1)), reverse=True)
    print('Largest estimates', [(n, round(log2(value), 5)) for value, n in results[:12]])
    assert results[0][0] < 2**283
