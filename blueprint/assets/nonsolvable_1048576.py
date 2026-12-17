"""Count nonsolvable groups through order 1048575."""

from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import log2

from cohomology_12288 import bounds_12288, gl, higman_lower, prime_part
from minimal_normal_65536 import factors, normal_kernel_bounds
from nonsolvable_524288 import nonsolvable_bound as previous_bound
from nonsolvable_131072 import a5_and_s5, a6_extensions, l27_and_pgl27, presentation_bound
from other_32768 import simple_extension
from simple_orders import simple_orders


SIMPLE = tuple(row for row in simple_orders() if row[0] < 2**20)
assert len(SIMPLE) == 57
LIMIT = 1048575
POSSIBLE_ORDERS = {
    order
    for size, _ in SIMPLE
    for order in range((524288 // size + 1) * size, LIMIT + 1, size)
}


def radical_free_counts():
    socles = list(SIMPLE)
    for i, j in combinations_with_replacement(range(len(SIMPLE)), 2):
        order_i, outer_i = SIMPLE[i]
        order_j, outer_j = SIMPLE[j]
        if order_i * order_j <= LIMIT:
            socles.append((order_i * order_j, outer_i * outer_j * (2 if i == j else 1)))
    socles.extend(((216000, 48), (604800, 16)))
    counts = defaultdict(int)
    for order, outer in socles:
        for index in range(1, min(outer, LIMIT // order) + 1):
            if outer % index == 0:
                counts[order * index] += outer**sum(factors(index).values())
    return counts


RADICAL_FREE = radical_free_counts()


def verify_exceptional_quotients():
    expected = {
        688128: {168, 336},
        737280: {60, 120, 360, 720, 1440},
        860160: {60, 120, 168, 336},
        983040: {60, 120},
        1032192: {168, 336, 504},
    }
    for order, quotients in expected.items():
        assert all(order % (first * second) != 0
                   for (first, _), (second, _) in combinations_with_replacement(SIMPLE, 2))
        computed = {size * index for size, outer in SIMPLE for index in range(1, outer + 1)
                    if outer % index == 0 and order % (size * index) == 0}
        assert computed == quotients


@cache
def nonsolvable_bound(order):
    assert 1 <= order <= LIMIT
    if order < 524288:
        return previous_bound(order)
    if order not in POSSIBLE_ORDERS:
        return 0
    if order == 688128:
        return (simple_extension(order // 168, 7, 3)
                + simple_extension(order // 336, 3, 3))
    if order == 737280:
        radical = 12288
        marked_five = sum(bounds_12288()) * prime_part(gl(12), 5) * radical**15
        return marked_five + presentation_bound(order // 120, 2, 5, 5) + a6_extensions(order)
    if order == 860160:
        return a5_and_s5(order) + l27_and_pgl27(order)
    if order == 983040:
        return (simple_extension(order // 60, 3, 2)
                + simple_extension(order // 120, 5, 4))
    if order == 1032192:
        return (presentation_bound(order // 168, 2, 4, 7)
                + presentation_bound(order // 336, 2, 4)
                + presentation_bound(order // 504, 2, 4))
    return RADICAL_FREE.get(order, 0) + sum(normal_kernel_bounds(order, nonsolvable_bound))


if __name__ == '__main__':
    verify_exceptional_quotients()
    numerator, denominator = higman_lower(13, 7)
    assert numerator > 2**422 * denominator
    print('Higman lower bits', log2(numerator) - log2(denominator))
    results = sorted(((nonsolvable_bound(n), n) for n in POSSIBLE_ORDERS), reverse=True)
    total = sum(value for value, _ in results)
    assert total < 2**414
    print('Number of possible nonsolvable orders', len(results))
    print('Aggregate upper bound', total)
    print('Aggregate exponent', log2(total))
    print('Largest estimates', [(n, round(log2(value), 5)) for value, n in results[:12]])
