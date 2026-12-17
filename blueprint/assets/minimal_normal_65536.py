"""Bound finite group counts by extensions with elementary abelian kernels."""

from functools import cache
from math import prod
from sys import argv

from odd_parts_32768 import linear_order, prime_part, rows


@cache
def factors(number):
    result = {}
    prime = 2
    while prime * prime <= number:
        while number % prime == 0:
            result[prime] = result.get(prime, 0) + 1
            number //= prime
        prime += 1
    if number > 1:
        result[number] = 1
    return result


def extension_factor(order, prime, rank):
    """Bound extensions of a quotient of this order by C_p of the given rank."""
    linear = linear_order(rank, prime)
    actions = 1
    conjugacy_gain = 1
    quotient_factors = factors(order)
    for q, exponent in quotient_factors.items():
        sylow_order = prime_part(linear, q)
        if sylow_order == 1:
            continue
        actions *= linear * sylow_order**(exponent - 1)
        conjugacy_gain = max(conjugacy_gain, linear // sylow_order)
    exponent = quotient_factors.get(prime, 0)
    cohomology = prime**(rank * exponent * (exponent + 1) // 2)
    return (actions // conjugacy_gain) * cohomology


def normal_kernel_bounds(order, quotient_bound):
    for prime, exponent in factors(order).items():
        for rank in range(1, exponent + 1):
            quotient = order // prime**rank
            quotient_count = quotient_bound(quotient)
            if quotient_count:
                yield quotient_count * extension_factor(quotient, prime, rank)


@cache
def solvable_bound(order):
    if order == 19683:
        return 5937876645
    if order <= len(rows) and rows[order - 1][1] >= 0:
        return rows[order - 1][1]
    order_factors = factors(order)
    if len(order_factors) == 1:
        prime, exponent = next(iter(order_factors.items()))
        # A finite p-group has a central subgroup of order p.
        return solvable_bound(order // prime) * prime**(exponent * (exponent - 1) // 2)
    return sum(normal_kernel_bounds(order, solvable_bound))


@cache
def nonsolvable_38880_bound(order):
    assert 38880 % order == 0
    if rows[order - 1][0] >= 0:
        return rows[order - 1][0]
    radical_free = {60: 1, 120: 1, 360: 1, 720: 3, 1440: 1}.get(order, 0)
    return radical_free + sum(normal_kernel_bounds(order, nonsolvable_38880_bound))


def odd_core_examples():
    result = {}
    for order in range(32769, 50001):
        if min(rows[order - 1][:2]) >= 0:
            continue
        odd_part = order // (order & -order)
        if odd_part % 81 and odd_part % 125:
            continue
        nonsolvable = (nonsolvable_38880_bound(order) if order == 38880
                       else rows[order - 1][0])
        assert nonsolvable >= 0
        result[order] = solvable_bound(order) + nonsolvable
    return result


if __name__ == '__main__':
    if '--all' in argv:
        # Omit the smaller powers of 2 and use the m=15 theorem below 32769.
        results = [(solvable_bound(order), order) for order in range(32769, 65536)]
        print('Largest solvable estimates', sorted(results, reverse=True)[:12])
        print('Orders whose solvable estimate is at least 2^197:',
              [order for bound, order in results if bound >= 2**197])
    else:
        results = odd_core_examples()
        assert len(results) == 16
        assert max(results.values()) < 2**191
        assert nonsolvable_38880_bound(38880) < 2**99
        for order, bound in results.items():
            print(order, bound)
