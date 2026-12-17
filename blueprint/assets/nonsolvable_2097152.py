"""Bound nonsolvable group counts for new orders in the m=21 comparison."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import factorial, log2, prod

from cohomology_12288 import gl, higman_lower, prime_part
from minimal_normal_65536 import factors, normal_kernel_bounds
from mixed_radical_m21 import QUOTIENTS as MIXED_QUOTIENTS
from mixed_radical_m21 import bounds as mixed_radical_bounds
from nonsolvable_1048576 import nonsolvable_bound as previous_bound
from screen_1048576 import group_bound, kernels
from simple_orders import simple_orders

LOW = 2**20
HIGH = 2**21
SIMPLE = tuple(row for row in simple_orders() if row[0] < 2**21)
POSSIBLE_ORDERS = {
    order
    for size, _ in SIMPLE
    for order in range((LOW // size + 1) * size, HIGH, size)
}


def socle_types(length):
    for indices in combinations_with_replacement(range(len(SIMPLE)), length):
        order = prod(SIMPLE[i][0] for i in indices)
        if order < HIGH:
            outer = prod(SIMPLE[i][1] for i in indices)
            outer *= prod(factorial(m) for m in Counter(indices).values())
            yield order, outer


def radical_free_counts():
    assert len(SIMPLE) == 67
    assert 60**4 > HIGH
    assert sorted(socle_types(3)) == [
        (216000, 48), (604800, 16), (1296000, 32),
        (1693440, 16), (1814400, 24),
    ]
    counts = defaultdict(int)
    for length in (1, 2, 3):
        for order, outer in socle_types(length):
            for index in range(1, min(outer, (HIGH - 1) // order) + 1):
                if outer % index == 0:
                    counts[order * index] += outer**sum(factors(index).values())
    return counts


RADICAL_FREE = radical_free_counts()


MARKED_QUOTIENTS = {
    1376256: {168: (7, 3), 336: (3, 3)},
    1720320: {60: (5, 2), 120: (5, 4), 168: (7, 3), 336: (3, 3)},
    1966080: {60: (3, 2), 120: (5, 4)},
}
MIXED_BOUNDS = mixed_radical_bounds()


def verify_quotients(order, quotients):
    assert all(order % socle != 0 for socle, _ in socle_types(2))
    computed = {
        size * index for size, outer in SIMPLE for index in range(1, outer + 1)
        if outer % index == 0 and order % (size * index) == 0
    }
    assert computed == set(quotients)


def marked_extension(radical, marked_prime, remaining_relators):
    radical_factors = factors(radical)
    assert marked_prime not in radical_factors
    exponent = radical_factors[2]
    if len(radical_factors) == 1:
        return sum(kernels(exponent, rank) * prime_part(gl(rank), marked_prime)
                   * radical**(rank + remaining_relators)
                   for rank in range(1, exponent + 1))
    odd_prime, = set(radical_factors) - {2}
    assert radical_factors[odd_prime] == 1
    marked_choices = prime_part(gl(exponent) * (odd_prime - 1), marked_prime)
    return group_bound(radical) * marked_choices * radical**(exponent + 1 + remaining_relators)


@cache
def nonsolvable_bound(order):
    assert 1 <= order < HIGH
    if order < LOW:
        return previous_bound(order)
    if order not in POSSIBLE_ORDERS:
        return 0
    if order in MARKED_QUOTIENTS:
        quotients = MARKED_QUOTIENTS[order]
        verify_quotients(order, quotients)
        return sum(marked_extension(order // quotient, *presentation)
                   for quotient, presentation in quotients.items())
    if order in MIXED_BOUNDS:
        verify_quotients(order, (quotient for quotient, *_ in MIXED_QUOTIENTS[order]))
        return MIXED_BOUNDS[order]
    return RADICAL_FREE.get(order, 0) + sum(normal_kernel_bounds(order, nonsolvable_bound))


def main():
    numerator, denominator = higman_lower(13, 8)
    print("Higman lower bits", log2(numerator) - log2(denominator), flush=True)
    results = sorted(((nonsolvable_bound(n), n) for n in POSSIBLE_ORDERS), reverse=True)
    assert len(results) == 23502
    print("Number of possible nonsolvable orders", len(results))
    total = sum(value for value, _ in results)
    assert total < 2**474
    assert 2**498 * denominator < numerator
    print("Aggregate exponent", log2(total))
    print("Largest estimates", [(n, round(log2(value), 6)) for value, n in results[:15]])
    for order in sorted(set(MARKED_QUOTIENTS) | set(MIXED_BOUNDS)):
        print("Exceptional estimate", order, round(log2(nonsolvable_bound(order)), 6))


if __name__ == "__main__":
    main()
