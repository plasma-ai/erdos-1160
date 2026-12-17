"""Count extensions above a fixed quotient by the solvable radical."""

from collections import defaultdict
from functools import cache
from itertools import product
from math import log2, prod

from elementary_central_burnside import gaussian
from minimal_normal_65536 import factors

QUOTIENTS_29491200 = {
    60: 1, 120: 1, 360: 1, 720: 3, 1440: 1,
    3600: 1, 7200: 5, 14400: 3, 28800: 1,
}


@cache
def radical_quotient_bound(order, quotient_order):
    """Bound types above one fixed radical-free quotient of the given order."""
    assert order % quotient_order == 0
    quotient_factors = factors(quotient_order)
    factorization = factors(order)
    primes = tuple(factorization)
    base = tuple(quotient_factors.get(prime, 0) for prime in primes)
    final = tuple(factorization[p] for p in primes)
    rank_ranges = [range(1, e + 1) if e else (0,) for e in base]
    counts = {base: dict.fromkeys(product(*rank_ranges), 1)}

    for exponents in product(*(range(low, high + 1) for low, high in zip(base, final))):
        if exponents == base:
            continue
        row = defaultdict(int)
        for i, p in enumerate(primes):
            for dimension in range(1, exponents[i] - base[i] + 1):
                prior = list(exponents)
                prior[i] -= dimension
                prior = tuple(prior)
                actions = 1 if p == 2 and dimension == 1 else prod(
                    q**e for q, e in zip(primes, prior))
                for ranks, count in counts[prior].items():
                    rank = ranks[i]
                    relations = rank * (2 * prior[i] + 1 - rank) // 2
                    for gain in range(dimension + 1):
                        intersection = dimension - gain
                        choices = gaussian(dimension, intersection, p) * p**(intersection * relations)
                        outcome = (*ranks[:i], rank + gain, *ranks[i + 1:])
                        row[outcome] += count * actions * choices
        counts[exponents] = row
    return sum(counts[final].values())


def bound_29491200():
    return sum(copies * radical_quotient_bound(29491200, order)
               for order, copies in QUOTIENTS_29491200.items())


if __name__ == '__main__':
    for quotient_order in QUOTIENTS_29491200:
        upper = radical_quotient_bound(29491200, quotient_order)
        print('Quotient order', quotient_order, 'per-type exponent', log2(upper))
    bound = bound_29491200()
    if bound >= 2**725:
        raise AssertionError('The count at order 29491200 exceeded its bound')
    print('Total exponent at order 29491200', log2(bound))
