"""Bound the seven composite odd parts that need a fixed Sylow count at m=26."""

from functools import cache
from itertools import product
from math import comb, log2, prod

from cohomology_12288 import gl, higman_lower, prime_part
from minimal_normal_65536 import factors
from mixed_16384 import known
from order_1572864 import kernel_rank_bounds as ranks_at_19
from order_786432 import kernel_rank_bounds as ranks_at_18


ORDERS = ((19, 75), (19, 81), (19, 99), (18, 135), (18, 189), (18, 225), (18, 243))
RANK_BOUNDS = {18: cache(ranks_at_18), 19: ranks_at_19}


def fitting_profiles(prime, exponent):
    for rank in range(1, exponent + 1):
        outer_order = prime**(rank * (exponent - rank)) * gl(rank, prime)
        copies = 1 if rank in (1, exponent) else known(prime**exponent)
        yield outer_order, copies


def quotient_bounds(sylow_exponent, odd_part):
    counts = [0] * (sylow_exponent + 1)
    odd_factors = factors(odd_part)
    primes = tuple(odd_factors)
    for exponents in product(*(range(exponent + 1) for exponent in odd_factors.values())):
        fitting = {prime: exponent for prime, exponent in zip(primes, exponents) if exponent}
        if not fitting:
            continue
        odd_quotient_factors = {prime: odd_factors[prime] - exponent
                                for prime, exponent in zip(primes, exponents)}
        odd_quotient = prod(prime**exponent for prime, exponent in odd_quotient_factors.items())
        cohomology = prod(prime**(exponent * odd_quotient_factors[prime]
                                  * (odd_quotient_factors[prime] + 1) // 2)
                          for prime, exponent in fitting.items())
        for profile in product(*(fitting_profiles(*factor) for factor in fitting.items())):
            outer_order, copies = map(prod, zip(*profile))
            if outer_order % odd_quotient:
                continue
            outer_two = prime_part(outer_order, 2)
            odd_choices = prod(outer_order * prime_part(outer_order, prime)**(exponent - 1)
                               for prime, exponent in odd_quotient_factors.items() if exponent)
            max_j = min(sylow_exponent, outer_two.bit_length() - 1)
            for j in range(1, max_j + 1):
                counts[j] += copies * outer_two**j * odd_choices * cohomology
    return counts


def normal_actions(sylow_exponent, rank, odd_part):
    linear = gl(rank, 2)
    automorphisms = linear << (rank * (sylow_exponent - rank))
    image_sylows = []
    choices = 1
    for prime, exponent in factors(odd_part).items():
        image_size = prime_part(linear, prime)
        if image_size != 1:
            choices *= automorphisms * image_size**(exponent - 1)
            image_sylows.append(image_size)
    if not image_sylows:
        return 1
    return choices // (automorphisms // min(image_sylows))


def bound(sylow_exponent, odd_part):
    normal_sylow_quotients = known(odd_part)
    result = 0
    quotients = quotient_bounds(sylow_exponent, odd_part)
    for rank, count in RANK_BOUNDS[sylow_exponent]().items():
        result += count * normal_sylow_quotients * normal_actions(sylow_exponent, rank, odd_part)
        for j, quotient_count in enumerate(quotients[1:], start=1):
            kernel_exponent = sylow_exponent - j
            kernel_rank = min(kernel_exponent, 1 + 2**j * (rank - 1))
            action_count = 2**(j * rank + kernel_exponent * kernel_rank)
            action_count *= comb((odd_part + 1) * kernel_rank, kernel_rank)
            result += count * quotient_count * action_count
    return result


def bounds():
    return {odd_part << sylow_exponent: bound(sylow_exponent, odd_part)
            for sylow_exponent, odd_part in ORDERS}


if __name__ == '__main__':
    upper = bounds()
    for order, value in upper.items():
        print('Order', order, 'solvable exponent', log2(value))
    total = sum(upper.values())
    numerator, denominator = higman_lower(17, 9)
    print('Aggregate exponent', log2(total))
    if total >= 2**969 or 16 * total * denominator >= numerator:
        raise AssertionError('The seven solvable counts exceeded the comparison allowance')
