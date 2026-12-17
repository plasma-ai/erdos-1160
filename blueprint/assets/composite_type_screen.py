"""Screen solvable groups at m=25 by exponent type before screening orders."""

from fractions import Fraction
from functools import cache
from math import log2
from sys import argv

from cohomology_12288 import higman_lower
from odd_order_comparison import ceil_fraction


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23)
WEIGHTS = tuple(Fraction((p**1000).bit_length() - 1, 1000) for p in PRIMES)


def exponent_words(budget, position=0, prefix=()):
    if sum(prefix) >= 2:
        yield prefix, budget
    if position < len(WEIGHTS):
        weight = WEIGHTS[position]
        for exponent in range(1, int(budget // weight) + 1):
            yield from exponent_words(budget - exponent * weight, position + 1, prefix + (exponent,))


def solvable_upper(exponents, weights, dyadic_bound):
    @cache
    def recurse(word):
        indices = [i for i, e in enumerate(word) if e]
        if not indices:
            return 1
        if len(indices) == 1:
            i, = indices
            e = word[i]
            if i == 0:
                return dyadic_bound(e)
            return sum(2**ceil_fraction(weights[i] * Fraction(e * d * (e - d), 2))
                       for d in range(1, e + 1))
        total = 0
        for i in indices:
            exponent = word[i]
            other = sum(word) - exponent
            for rank in range(1, exponent + 1):
                remaining = exponent - rank
                lifts = remaining * rank * exponent // 2 + rank**2 * other
                quotient = word[:i] + (remaining,) + word[i + 1:]
                total += recurse(quotient) << ceil_fraction(weights[i] * lifts)
        return total

    return recurse(exponents)


def normal_rank_bound(exponent):
    return sum(1 << (exponent * d * (exponent - d) // 2) for d in range(1, exponent + 1))


def failing_types(m, lower, dyadic_bound=normal_rank_bound, *, report=False):
    if not sum(WEIGHTS) > m:
        raise AssertionError('Need more prime weights for this comparison exponent')
    threshold = lower / 2**(m + 5)
    failing = []
    for a in range(1, m):
        passed = 0
        failures = []
        for word, residual in exponent_words(m - a):
            largest = 0
            for i, e in enumerate(word):
                weights = [Fraction(1), *WEIGHTS[:len(word)]]
                weights[i + 1] += residual / e
                largest = max(largest, solvable_upper((a, *word), weights, dyadic_bound))
            if largest >= threshold:
                failures.append((word, round(log2(largest), 6)))
                failing.append((a, word))
            else:
                passed += 1
        if report and (passed or failures):
            print(a, 'passed', passed, 'failed', len(failures), failures[:30], flush=True)
    return failing


def main(exact):
    m = 25
    lower = max(Fraction(*higman_lower(rank, m - rank)) for rank in range(1, m))
    if exact:
        from screen_16777216 import kernels

        @cache
        def dyadic_bound(exponent):
            return sum(kernels(exponent, rank) for rank in range(1, exponent + 1))
    else:
        dyadic_bound = normal_rank_bound

    print('All failing types', failing_types(m, lower, dyadic_bound, report=True), flush=True)


if __name__ == '__main__':
    main('--exact' in argv)
