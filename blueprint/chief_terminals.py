"""Compare finite radical-free counts to the numerical chief-factor majorant."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod

from assets.simple_orders import simple_orders


@cache
def factors(n):
    answer = []
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            answer.append((p, e))
        p = 3 if p == 2 else p + 2
    if n > 1:
        answer.append((n, 1))
    return tuple(answer)


def divisors(n):
    values = [1]
    for p, e in factors(n):
        values = [v * p**i for v in values for i in range(e + 1)]
    return values


@cache
def subgroup_bound(order, suborder):
    if suborder in (1, order):
        return 1
    # A subgroup can be specified by at most Omega(suborder) generators.
    length = sum(e for _, e in factors(suborder))
    return order ** length


def terminal_counts(simple, limit):
    simple = sorted(simple)
    result = Counter()

    def extend(start, socle, outer, previous, repeats):
        if socle > 1:
            for index in divisors(outer):
                if socle * index < limit:
                    result[socle * index] += subgroup_bound(outer, index)
        for i in range(start, len(simple)):
            order, automorphisms = simple[i]
            if socle * order >= limit:
                break
            multiplicity = repeats + 1 if i == previous else 1
            extend(i, socle * order, outer * automorphisms * multiplicity, i, multiplicity)

    extend(0, 1, 1, -1, 0)
    return result


@cache
def cyclic_paths(primes, exponents):
    """Contribution from cyclic steps, retaining only the module choices."""
    if not any(exponents):
        return 1
    total = 0
    for i, (p, e) in enumerate(zip(primes, exponents)):
        if e:
            previous = exponents[:i] + (e - 1,) + exponents[i+1:]
            actions = prod(q**f for q, f in zip(primes, previous) if (p-1) % q == 0)
            total += actions * cyclic_paths(primes, previous)
    return total


def main():
    limit = 2**29
    counts = terminal_counts(simple_orders(), limit)
    ratios = []
    for order, quantity in counts.items():
        primes, exponents = zip(*factors(order))
        routes = cyclic_paths(primes, exponents)
        ratios.append((Fraction(quantity, routes), order, quantity, routes))
    print('Orders:', len(counts))
    for row in sorted(ratios, reverse=True)[:10]:
        print(*row)
    # Every elementary quotient step moves to an earlier dyadic interval.
    total = sum(max((r for r, n, _, _ in ratios if n.bit_length()==m), default=0)
                for m in range(1, limit.bit_length()))
    print('Sum of worst terminal charges by dyadic interval:', total, float(total))
    if total >= Fraction(20201, 10**6):
        raise ArithmeticError('The terminal charge reaches 0.020201.')


if __name__ == '__main__':
    main()
