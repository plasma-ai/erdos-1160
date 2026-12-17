"""Bound nonsolvable group counts for new orders in the m=24 comparison."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import factorial, log2, prod

from cohomology_12288 import gl, higman_lower, prime_part
from cofactors_5_9_27 import bound_5
from cofactors_15_45 import small_cofactor_bound
from minimal_normal_65536 import factors, normal_kernel_bounds
from nonsolvable_8388608 import QUOTIENTS as PREVIOUS_QUOTIENTS
from nonsolvable_8388608 import nonsolvable_bound as previous_bound
from order_comparison_32768 import largest_order_bound
from order_comparison_65536 import main_order_bound
from screen_2097152 import group_bound, kernels
from simple_orders import simple_orders

LOW = 2**23
HIGH = 2**24
SIMPLE = tuple(row for row in simple_orders() if row[0] < 2**24)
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
    if tuple(len(socle_types(k)) for k in (1, 2, 3, 4)) != (110, 163, 22, 1):
        raise AssertionError('Unexpected socle type counts')
    if socle_types(4) != [(12960000, 384)]:
        raise AssertionError('Unexpected four-factor socle types')
    new_triples = sorted((order, outer) for order, outer in socle_types(3) if order >= LOW)
    if new_triples != [
        (8812800, 16), (9072000, 16), (10160640, 32), (10886400, 24),
        (11007360, 8), (12312000, 16), (14224896, 24), (14256000, 16),
        (14688000, 32), (15240960, 36),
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

# Each row records quotient order, multiplicity, relator count, and any mark.
QUOTIENTS = {2 * order: presentations for order, presentations in PREVIOUS_QUOTIENTS.items()}
QUOTIENTS.update({
    8847360: ((60, 1, 3, 5), (120, 1, 4, 5), (360, 1, 4, 5), (720, 3, 5, None), (1440, 1, 5, None)),
    10813440: ((60, 1, 3, 3), (120, 1, 4, 5), (660, 1, 4, None), (1320, 1, 5, None)),
    11796480: ((60, 1, 3, 5), (120, 1, 5, 5), (360, 1, 4, 5), (720, 3, 5, None), (1440, 1, 5, None)),
    15138816: ((168, 1, 4, 7), (336, 1, 4, 3)),
    16711680: ((60, 1, 3, 5), (120, 1, 4, 5), (4080, 1, 4, None), (8160, 1, 4, None), (16320, 1, 5, None)),
})
ADDITIONAL_REFINEMENT = 15138816


def generic_bound(order):
    return RADICAL_FREE.get(order, 0) + sum(normal_kernel_bounds(order, previous_bound))


@cache
def radical_order_bound(radical):
    factorization = factors(radical)
    upper = group_bound(radical)
    if factorization.keys() == {2, 5} and factorization[5] == 1:
        return min(upper, bound_5(kernels, sylow_exponent=factorization[2]))
    if factorization.keys() == {2, 3} and factorization[3] == 2:
        return min(upper, small_cofactor_bound(9, factorization[2], kernels))
    if radical == 49152:
        return min(upper, main_order_bound())
    if radical == 24576:
        return min(upper, largest_order_bound())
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
    if possible_quotients != {quotient for quotient, *_ in QUOTIENTS[order]}:
        raise AssertionError(f'Incomplete almost-simple quotient list for order {order}')
    return sum(copies * extensions(order // quotient, relators, marked)
               for quotient, copies, relators, marked in QUOTIENTS[order])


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
    numerator, denominator = higman_lower(15, 9)
    print('Higman lower exponent', log2(numerator) - log2(denominator), flush=True)
    if len(POSSIBLE_ORDERS) != 188022:
        raise AssertionError('Unexpected number of possible nonsolvable orders')
    print('Possible orders', len(POSSIBLE_ORDERS))
    generic = {order: generic_bound(order) for order in POSSIBLE_ORDERS}
    exceptions = {order for order, upper in generic.items() if upper * denominator >= numerator}
    if exceptions != set(QUOTIENTS) - {ADDITIONAL_REFINEMENT}:
        raise AssertionError(f'Unexpected nonsolvable exceptions: {sorted(exceptions)}')
    ordinary_sum = sum(upper for order, upper in generic.items() if order not in QUOTIENTS)
    refined = {order: nonsolvable_bound(order) for order in QUOTIENTS}
    total = ordinary_sum + sum(refined.values())
    if total >= 2**763 or 2**14 * total * denominator >= numerator:
        raise AssertionError('The nonsolvable subtotal exceeded its comparison bound')
    print('Aggregate exponent', log2(total))
    print('Subtotal without refinements', log2(ordinary_sum))
    caps = (582, 758, 550, 513, 708, 613, 445, 674, 727, 535)
    for (order, upper), cap in zip(sorted(refined.items()), caps, strict=True):
        if upper >= 2**cap:
            raise AssertionError(f'The refined estimate for order {order} exceeded its bound')
        print('Refined estimate', order, log2(upper))


if __name__ == '__main__':
    main()
