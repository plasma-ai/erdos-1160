"""Evaluate upper bounds on solvable group counts after m=15."""
from functools import cache
from math import log2, prod

import other_32768 as fitting
from cohomology_12288 import bounds_12288, higman_lower
from corank_four_bounds import upper_rank_nine, upper_rank_ten
from minimal_normal_65536 import solvable_bound as minimal_normal_bound
from mixed_16384 import ROWS, count_by_rank, mixed_bounds
from odd_parts_16384 import bounds as odds_16384
from odd_parts_32768 import bounds as odds_32768
from order_comparison_32768 import largest_order_bound
from tensor_kernel_bounds import kernel_bound

prior = fitting.earliest_bounds | mixed_bounds() | odds_16384
prior[12288] = sum(bounds_12288())
prior |= fitting.other_bounds() | odds_32768
prior[24576] = largest_order_bound()
refined = {9: upper_rank_nine(), 10: upper_rank_ten()}


@cache
def kernels(exponent, rank):
    if exponent == 13 and rank in refined:
        return min(refined[rank], kernel_bound(exponent, rank))
    if exponent >= 11:
        return kernel_bound(exponent, rank)
    return count_by_rank(exponent, rank)


@cache
def prime_power(prime, exponent):
    if exponent == 1:
        return 1
    n = prime**exponent
    if n in prior:
        return prior[n]
    if n <= len(ROWS) and min(ROWS[n - 1][:2]) >= 0:
        return sum(ROWS[n - 1][:2])
    if prime == 2:
        return sum(kernels(exponent, rank) for rank in range(1, exponent + 1))
    bound = sum(prime**(exponent * rank * (exponent - rank) // 2)
                for rank in range(1, exponent + 1))
    quotient = prime**(exponent - 1)
    max_relations = (exponent - 1) * exponent // 2
    bound = min(bound, prime_power(prime, exponent - 1) * prime**max_relations)
    return bound


@cache
def group_bound(n):
    if n in prior:
        return prior[n]
    if n <= len(ROWS) and min(ROWS[n - 1][:2]) >= 0:
        return sum(ROWS[n - 1][:2])
    factors = fitting.factors(n)
    if len(factors) == 1:
        return prime_power(*factors[0])
    raise ValueError(n)


fitting.group_bound = group_bound
fitting.kernels = kernels


@cache
def degree(p):
    exponent = p - 1
    for prime, _ in fitting.factors(p - 1):
        while exponent % prime == 0 and pow(2, exponent // prime, p) == 1:
            exponent //= prime
    return exponent


fitting.degree = degree


@cache
def bound(n):
    if n <= len(ROWS) and ROWS[n - 1][1] >= 0:
        return ROWS[n - 1][1]
    factors = fitting.factors(n)
    if len(factors) == 1:
        return prime_power(*factors[0])
    value = fitting.solvable_bound(n)
    if n % 2:
        value += prod(prime_power(p, e) for p, e in factors)
    return value


def main():
    target = higman_lower(10, 6)
    assert target[0] > 2**197 * target[1]
    results = []
    for n in range(32769, 65536):
        if n == 49152:
            continue
        value = min(bound(n), minimal_normal_bound(n))
        results.append((value, n))
    assert max(value for value, _ in results) * target[1] < target[0]
    print('solvable bounds available for', len(results), 'orders')
    print('largest finite bounds', [(n, round(log2(v), 5)) for v, n in sorted(results, reverse=True)[:16] if v])


if __name__ == '__main__':
    main()
