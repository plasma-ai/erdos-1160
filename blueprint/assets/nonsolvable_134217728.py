"""Bound nonsolvable group counts in the m=27 comparison."""

from collections import Counter, defaultdict
from functools import cache
from heapq import merge
from itertools import combinations_with_replacement, groupby
from math import factorial, gcd, log2, prod

from cohomology_12288 import gl, higman_lower, prime_part
from fixed_radical_quotient import radical_quotient_bound
from minimal_normal_65536 import factors, normal_kernel_bounds
from nonsolvable_33554432 import PREVIOUS_QUOTIENTS, extensions
from nonsolvable_67108864 import REFINED_CAPS as PREVIOUS_CAPS
from nonsolvable_67108864 import SIMPLE as PREVIOUS_SIMPLE
from nonsolvable_67108864 import nonsolvable_bound as previous_bound
from nonsolvable_cofactor_fifteen_m27 import bound as bound_125829120
from order_393216 import bound as bound_393216
from order_786432 import bound as bound_786432
from order_1572864 import bound as bound_1572864
from simple_orders import simple_orders

LOW = 2**26
HIGH = 2**27
SIMPLE = tuple(row for row in simple_orders() if row[0] < 2**27)
SIMPLE_ORDERS = tuple(sorted({order for order, _ in SIMPLE}))


def possible_orders():
    progressions = (range((LOW // size + 1) * size, HIGH, size) for size in SIMPLE_ORDERS)
    yield from (order for order, _ in groupby(merge(*progressions)))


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
    if tuple(len(socle_types(k)) for k in (1, 2, 3, 4)) != (174, 376, 88, 5):
        raise AssertionError('Unexpected socle type counts')
    if sorted(socle_types(4)) != [
        (12960000, 384), (36288000, 96), (77760000, 192),
        (101606400, 64), (108864000, 144),
    ]:
        raise AssertionError('Unexpected four-factor socle types')
    counts = defaultdict(int)
    for length in (1, 2, 3, 4):
        for order, outer in socle_types(length):
            for index in range(1, min(outer, (HIGH - 1) // order) + 1):
                if outer % index == 0:
                    counts[order * index] += outer**sum(factors(index).values())
    return counts


RADICAL_FREE = radical_free_counts()
DEDICATED_RADICALS = {393216: bound_393216, 786432: bound_786432, 1572864: bound_1572864}
PRESENTATION_ORDERS = {88080384, 94371840, 132120576}
BOUND_CUTOFF = 2**1115
ADDITIONAL_REFINEMENTS = {82575360, 121896960}
REFINED_ORDERS = {2 * order for order in PREVIOUS_CAPS} | {80216064} | ADDITIONAL_REFINEMENTS
REFINED_CAPS = {
    70778880: 981, 77070336: 960, 78643200: 1107, 80216064: 943,
    82575360: 850, 86507520: 961, 88080384: 791, 94371840: 956,
    99090432: 983, 102236160: 963, 110100480: 1109, 117964800: 984,
    121110528: 963, 121896960: 836, 125829120: 925, 132120576: 1099,
    133693440: 966,
}


def verify_simple_orders():
    new_linear = []
    for q in range(4, 648):
        factorization = factors(q)
        if len(factorization) == 1:
            divisor = gcd(2, q - 1)
            order = q * (q**2 - 1) // divisor
            if LOW < order < HIGH:
                new_linear.append((order, divisor * next(iter(factorization.values()))))
    q = 11
    divisor = gcd(3, q + 1)
    new_other = [(q**3 * (q**3 + 1) * (q**2 - 1) // divisor, 2 * divisor)]
    if tuple(sorted(new_linear + new_other)) != SIMPLE[len(PREVIOUS_SIMPLE):]:
        raise AssertionError('Unexpected new simple groups')


def generic_bound(order):
    return RADICAL_FREE.get(order, 0) + sum(normal_kernel_bounds(order, previous_bound))


def fixed_quotient_total(order):
    return sum(copies * radical_quotient_bound(order, size)
               for size, copies in RADICAL_FREE.items() if order % size == 0)


def extension_bound(radical, relators, marked):
    if radical not in DEDICATED_RADICALS:
        return extensions(radical, relators, marked)
    factorization = factors(radical)
    rank_cap = sum(factorization.values())
    upper = DEDICATED_RADICALS[radical]()
    if marked is None:
        return upper * radical**(2 * rank_cap + relators)
    if marked in factorization:
        raise AssertionError(f'Marked prime {marked} divides the radical order {radical}')
    choices = prod(prime_part(gl(exponent, p), marked) for p, exponent in factorization.items())
    return upper * choices * radical**(rank_cap + relators - 1)


def short_presentation_bound(order):
    if any(order % socle == 0 for socle, _ in socle_types(2)):
        raise AssertionError(f'Order {order} admits a two-factor socle')
    presentations = PREVIOUS_QUOTIENTS[order // 8]
    allowed = {size for size in RADICAL_FREE if order % size == 0}
    if allowed != {quotient for quotient, *_ in presentations}:
        raise AssertionError(f'Incomplete almost-simple quotient list for order {order}')
    return sum(copies * extension_bound(order // quotient, relators, marked)
               for quotient, copies, relators, marked in presentations)


def refined_bound(order):
    if order == 125829120:
        if {size for size in RADICAL_FREE if order % size == 0} != {60, 120}:
            raise AssertionError('Incomplete almost-simple quotient list for order 125829120')
        return bound_125829120()
    if order in PRESENTATION_ORDERS:
        return short_presentation_bound(order)
    return fixed_quotient_total(order)


def nonsolvable_bound(order):
    if not 1 <= order < HIGH:
        raise AssertionError(f'Order {order} is outside the count range')
    if order < LOW:
        return previous_bound(order)
    if not any(order % size == 0 for size in SIMPLE_ORDERS):
        return 0
    upper = generic_bound(order)
    if upper >= BOUND_CUTOFF:
        return min(upper, refined_bound(order))
    return upper


@cache
def comparison_subtotal():
    verify_simple_orders()
    numerator, denominator = higman_lower(17, 10)
    if numerator <= denominator * 2**1144:
        raise AssertionError('The Higman lower bound is below 2^1144')
    ordinary_sum = 0
    refined_sum = 0
    refinements = set()
    exceptions = set()
    count = 0
    for count, order in enumerate(possible_orders(), start=1):
        upper = generic_bound(order)
        if upper >= BOUND_CUTOFF:
            refinements.add(order)
            if upper * denominator >= numerator:
                exceptions.add(order)
            refined = min(upper, refined_bound(order))
            if order not in REFINED_CAPS or refined >= 2**REFINED_CAPS[order]:
                raise AssertionError(f'The refined estimate for order {order} exceeds its cap')
            refined_sum += refined
        else:
            ordinary_sum += upper
        if count % 40000 == 0:
            factors.cache_clear()
            previous_bound.cache_clear()
    if count != 1504201:
        raise AssertionError(f'Unexpected count of possible orders: {count}')
    if refinements != REFINED_ORDERS or refinements != REFINED_CAPS.keys():
        raise AssertionError(f'Unexpected nonsolvable refinement orders: {sorted(refinements)}')
    if exceptions != REFINED_ORDERS - ADDITIONAL_REFINEMENTS:
        raise AssertionError(f'Unexpected nonsolvable exceptions: {sorted(exceptions)}')
    subtotal = ordinary_sum + refined_sum
    if subtotal >= 2**1110 or 32 * subtotal * denominator >= numerator:
        raise AssertionError('The nonsolvable subtotal exceeds the comparison')
    return count, subtotal


def main():
    numerator, denominator = higman_lower(17, 10)
    print('Higman lower exponent', log2(numerator) - log2(denominator), flush=True)
    count, subtotal = comparison_subtotal()
    print('Possible nonsolvable orders', count)
    print('Nonsolvable subtotal exponent', log2(subtotal))


if __name__ == '__main__':
    main()
