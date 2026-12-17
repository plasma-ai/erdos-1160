"""Bound nonsolvable group counts for new orders in the m=25 comparison."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import factorial, log2, prod

from cohomology_12288 import gl, higman_lower, prime_part
from fixed_radical_quotient import QUOTIENTS_29491200, radical_quotient_bound
from minimal_normal_65536 import factors, normal_kernel_bounds
from nonsolvable_16777216 import QUOTIENTS as PREVIOUS_QUOTIENTS
from nonsolvable_16777216 import nonsolvable_bound as previous_bound
from nonsolvable_16777216 import radical_order_bound as previous_radical_bound
from order_98304 import bound as bound_98304
from order_196608 import bound as bound_196608
from screen_4194304 import kernels
from simple_orders import simple_orders

LOW = 2**24
HIGH = 2**25
SIMPLE = tuple(row for row in simple_orders() if row[0] < 2**25)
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
    if tuple(len(socle_types(k)) for k in (1, 2, 3, 4)) != (128, 216, 37, 1):
        raise AssertionError('Unexpected socle type counts')
    if socle_types(4) != [(12960000, 384)]:
        raise AssertionError('Unexpected four-factor socle types')
    new_triples = sorted((order, outer) for order, outer in socle_types(3) if order >= LOW)
    if new_triples != [
        (18627840, 16), (19958400, 12), (20217600, 16), (21772800, 16),
        (21772800, 64), (21859200, 16), (23587200, 16), (24675840, 8),
        (25401600, 8), (26136000, 16), (28080000, 32), (28512000, 8),
        (30481920, 24), (30820608, 16), (33022080, 12),
    ]:
        raise AssertionError('Unexpected three-factor socle types')
    counts = defaultdict(int)
    for length in (1, 2, 3, 4):
        for order, outer in socle_types(length):
            for index in range(1, min(outer, (HIGH - 1) // order) + 1):
                if outer % index == 0:
                    counts[order * index] += outer**sum(factors(index).values())
    return counts


RADICAL_FREE = radical_free_counts()

ADDITIONAL_REFINEMENT = 19267584
FIXED_QUOTIENT_ORDER = 29491200
REFINED_ORDERS = {2 * order for order in PREVIOUS_QUOTIENTS} | {
    ADDITIONAL_REFINEMENT, 24772608, 25559040, FIXED_QUOTIENT_ORDER,
}
PRESENTATION_ORDERS = {22020096, 23592960, 31457280, 33030144}
DEDICATED_RADICALS = {98304: bound_98304, 196608: bound_196608}


def generic_bound(order):
    return RADICAL_FREE.get(order, 0) + sum(normal_kernel_bounds(order, previous_bound))


@cache
def radical_order_bound(radical):
    upper = previous_radical_bound(radical)
    if radical in DEDICATED_RADICALS:
        upper = min(upper, DEDICATED_RADICALS[radical]())
    return upper


def extensions(radical, relators, marked):
    factorization = factors(radical)
    rank_cap = sum(factorization.values())
    if marked is None:
        if factorization.keys() == {2}:
            return sum(kernels(factorization[2], rank) * radical**(2 * rank + relators)
                       for rank in range(1, factorization[2] + 1))
        return radical_order_bound(radical) * radical**(2 * rank_cap + relators)

    if marked in factorization:
        raise AssertionError('The marked prime must be coprime to the radical order')
    if factorization.keys() == {2}:
        return sum(kernels(factorization[2], rank) * prime_part(gl(rank), marked)
                   * radical**(rank + relators - 1)
                   for rank in range(1, factorization[2] + 1))
    choices = prod(prime_part(gl(exponent, p), marked) for p, exponent in factorization.items())
    return radical_order_bound(radical) * choices * radical**(rank_cap + relators - 1)


def short_presentation_bound(order):
    if any(order % socle == 0 for socle, _ in socle_types(2)):
        raise AssertionError(f'Order {order} admits a two-factor socle')
    possible_quotients = {
        size * index for size, outer in SIMPLE for index in range(1, outer + 1)
        if outer % index == 0 and order % (size * index) == 0
    }
    presentations = PREVIOUS_QUOTIENTS[order // 2]
    if possible_quotients != {quotient for quotient, *_ in presentations}:
        raise AssertionError(f'Incomplete almost-simple quotient list for order {order}')
    return sum(copies * extensions(order // quotient, relators, marked)
               for quotient, copies, relators, marked in presentations)


def fixed_quotient_total(order):
    quotients = {size: count for size, count in RADICAL_FREE.items() if order % size == 0}
    if order == FIXED_QUOTIENT_ORDER:
        if quotients.keys() != QUOTIENTS_29491200.keys():
            raise AssertionError('The quotient list for order 29491200 is incomplete')
        quotients = QUOTIENTS_29491200
    return sum(copies * radical_quotient_bound(order, size)
               for size, copies in quotients.items())


@cache
def nonsolvable_bound(order):
    assert 1 <= order < HIGH
    if order < LOW:
        return previous_bound(order)
    if order not in POSSIBLE_ORDERS:
        return 0
    if order in PRESENTATION_ORDERS:
        return short_presentation_bound(order)
    if order in REFINED_ORDERS:
        return fixed_quotient_total(order)
    return generic_bound(order)


def main():
    numerator, denominator = higman_lower(16, 9)
    print('Higman lower exponent', log2(numerator) - log2(denominator), flush=True)
    if len(POSSIBLE_ORDERS) != 376047:
        raise AssertionError('Unexpected number of possible nonsolvable orders')
    print('Possible orders', len(POSSIBLE_ORDERS))
    generic = {order: generic_bound(order) for order in POSSIBLE_ORDERS}
    exceptions = {order for order, upper in generic.items() if upper * denominator >= numerator}
    if exceptions != REFINED_ORDERS - {ADDITIONAL_REFINEMENT}:
        raise AssertionError(f'Unexpected nonsolvable exceptions: {sorted(exceptions)}')
    ordinary_sum = sum(upper for order, upper in generic.items() if order not in REFINED_ORDERS)
    refined = {order: nonsolvable_bound(order) for order in REFINED_ORDERS}
    total = ordinary_sum + sum(refined.values())
    if total >= 2**841 or 2**49 * total * denominator >= numerator:
        raise AssertionError('The nonsolvable subtotal exceeded its comparison bound')
    print('Aggregate exponent', log2(total))
    print('Subtotal without refinements', log2(ordinary_sum))
    for order, upper in sorted(refined.items()):
        if upper >= 2**838:
            raise AssertionError(f'The refined estimate for order {order} exceeded its bound')
        print('Refined estimate', order, log2(upper))


if __name__ == '__main__':
    main()
