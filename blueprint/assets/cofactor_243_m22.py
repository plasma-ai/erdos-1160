"""Use exact smaller quotient caps for the order 243*2^14 comparison."""

from functools import cache
from math import log2
from cohomology_12288 import higman_lower
from minimal_normal_65536 import extension_factor, factors, solvable_bound
from screen_4194304 import group_bound, kernels, use_m22_bounds


ORDER = 243 * 2**14


def prime_power_bound(prime, exponent):
    if prime == 2:
        return sum(kernels(exponent, d) for d in range(1, exponent + 1))
    return sum(prime**(exponent * d * (exponent - d) // 2) for d in range(1, exponent + 1))


def extension_terms(order, quotient_bound):
    for prime, exponent in factors(order).items():
        for rank in range(1, exponent + 1):
            quotient = order // prime**rank
            yield (prime, rank, quotient, quotient_bound(quotient) * extension_factor(quotient, prime, rank))


@cache
def quotient_bound(order):
    if order == 1:
        return 1
    factorization = factors(order)
    upper = min(solvable_bound(order), group_bound(order))
    if len(factorization) == 1:
        prime, exponent = next(iter(factorization.items()))
        return min(upper, prime_power_bound(prime, exponent))
    return min(upper, sum(term[-1] for term in extension_terms(order, quotient_bound)))


@cache
def terms():
    with use_m22_bounds():
        return tuple(extension_terms(ORDER, quotient_bound))


def bound():
    return sum(term[-1] for term in terms())


if __name__ == '__main__':
    numerator, denominator = higman_lower(14, 8)
    print('Largest terms', [(p, r, q, log2(upper)) for p, r, q, upper in sorted(
        terms(), key=lambda term: term[-1], reverse=True
    )[:8]], flush=True)
    upper = bound()
    print('Order 3981312 upper bound', upper, log2(upper), flush=True)
    assert upper * denominator < numerator
