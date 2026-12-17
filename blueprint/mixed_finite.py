"""Bound solvable groups at each order by their irreducible chief factors."""

from functools import cache
from itertools import product
from math import comb, factorial, isqrt, prod

SCALE = 1024
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
LOW = [(p**SCALE).bit_length() - 1 for p in PRIMES]


@cache
def upper_log(n):
    return (n**SCALE - 1).bit_length()


@cache
def paths(e):
    if e == 0:
        return 1
    return sum((r + 1) * paths(e - r) for r in range(1, e + 1))


def scaled_bound(exponents, weights):
    total = sum(e * (e**2 // 4) * x for e, x in zip(exponents, weights))
    for i, (e, x) in enumerate(zip(exponents, weights)):
        for f, y in zip(exponents[i + 1 :], weights[i + 1 :]):
            total += e * f * max(2 * x, y if i == 0 else 2 * y)
    interleavings = factorial(sum(exponents)) // prod(factorial(e) for e in exponents)
    choices = interleavings * prod(paths(e) for e in exponents)
    return total + 2 * upper_log(choices)


def types(m, a, prefix=()):
    i = len(prefix) + 1
    if prefix:
        yield (a, *prefix), m
    if i >= len(PRIMES):
        assert m < LOW[-1]
        return
    for e in range(1, m // LOW[i] + 1):
        yield from types(m - e * LOW[i], a, (*prefix, e))


@cache
def higman(m):
    def gl(d):
        return prod(2**d - 2**i for i in range(d))

    from fractions import Fraction

    return max(
        Fraction(
            prod(2 ** (d * (d + 1) // 2) - 2**i for i in range(m - d)),
            gl(d) * gl(m - d),
        )
        for d in range(1, m)
        if d * (d + 1) // 2 >= m - d
    )


def floor_log(frac):
    d = frac.numerator.bit_length() - frac.denominator.bit_length()
    return d - (frac.numerator < (frac.denominator << d))


def prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def actual(m, exponents, i=1, prefix=()):
    a = exponents[0]
    h = prod(p**e for p, e in zip(prefix, exponents[1:]))
    if i == len(exponents):
        if (h << a).bit_length() == m:
            yield h, (2, *prefix)
        return
    available = (2 ** (m - a) - 1) // h
    power = sum(exponents[i:])
    p = prefix[-1] + 2 if prefix else 3
    while p**power <= available:
        if prime(p):
            yield from actual(m, exponents, i + 1, (*prefix, p))
        p += 2


@cache
def gaussian(r, s, p):
    return prod(p**r - p**i for i in range(s)) // prod(p**s - p**i for i in range(s))


def choose(n, k):
    return comb(n, k) if n >= k >= 0 else 0


@cache
def relators(a, d):
    result = choose(d + 1, 2)
    for k in range(1, a - d + 1):
        for c in range(2, k + 2):
            for v in range(1, min(choose(d, 2), k - c + 2) + 1):
                slack = a - d - k
                if c == 2 and k > (1 + slack // 2) * v:
                    continue
                multiplier = min(
                    (d - 1) * (a - k) // 2, choose(d, 2) + choose(slack, 2)
                )
                for delta in range(2, d + 1):
                    gap = choose(delta, 2) - v
                    if gap < 0:
                        continue
                    b = max(i for i in range(1, delta + 1) if choose(i, 2) <= gap)
                    t = gap - choose(b, 2)
                    tensor = k * delta
                    if c == 2:
                        tensor = min(tensor, v * delta + slack * (k - v))
                    upper = (
                        multiplier
                        + tensor
                        - k
                        + d
                        - choose(delta, 3)
                        + choose(b, 3)
                        + choose(t, 2)
                    )
                    upper -= sum(max(0, delta - i) for i in range(3, c + 1))
                    result = max(result, upper)
    return result


@cache
def exact_bound(primes, exponents, ranks):
    if not any(exponents):
        return 1
    total = 0
    for i, (p, e, D) in enumerate(zip(primes, exponents, ranks)):
        if not e:
            continue
        hall = prod(q**f for j, (q, f) in enumerate(zip(primes, exponents)) if j != i)
        for r in range(1, e + 1):
            a = e - r
            prev = exponents[:i] + (a,) + exponents[i + 1 :]
            if r > 1 and hall == 1:
                continue
            if r == 1:
                modtypes = prod(
                    q**f
                    for j, (q, f) in enumerate(zip(primes, exponents))
                    if j != i and (p - 1) % q == 0
                )
            else:
                modtypes = hall // r
            for s in range(min(r, D) + 1):
                d = D - s
                if d > a or (d == 0) != (a == 0) or (a == 0 and s != r):
                    continue
                ds = ranks[:i] + (d,) + ranks[i + 1 :]
                mult = gaussian(r, s, p) * p ** ((r - s) * relators(a, d)) * modtypes
                total += exact_bound(primes, prev, ds) * mult
    return total


def exact_order(primes, exponents):
    return sum(
        exact_bound(primes, exponents, ds)
        for ds in product(*(range(1, e + 1) for e in exponents))
    )


FIRST_RESIDUAL_EXPONENT = {
    3: 19, 5: 19, 7: 19, 9: 19, 11: 19, 13: 19, 15: 19,
    17: 28, 19: 28, 21: 26, 23: 28, 25: 26, 27: 25, 29: 27, 31: 27,
}


def run():
    for m in range(19, 33):
        threshold = 2 * SCALE * (floor_log(higman(m)) - 1)
        failures = []
        count = 0
        for a in range(1, m - 1):
            for exponents, spare in types((m - a) * SCALE, a):
                upper = list(LOW[: len(exponents)])
                for i in range(1, len(exponents)):
                    w = upper.copy()
                    w[i] += (spare + exponents[i] - 1) // exponents[i]
                    if scaled_bound(exponents, w) >= threshold:
                        break
                else:
                    continue
                for h, primes in actual(m, exponents):
                    count += 1
                    weights = [upper_log(p) for p in primes]
                    if scaled_bound(exponents, weights) >= threshold:
                        if (
                            exact_order(primes, exponents).bit_length()
                            > floor_log(higman(m)) - 1
                        ):
                            failures.append((a, h))
        expected = [
            (m - h.bit_length(), h)
            for h, first_m in FIRST_RESIDUAL_EXPONENT.items()
            if m >= first_m
        ]
        assert sorted(failures, key=lambda pair: pair[1]) == expected, (m, failures)
        print(
            m,
            count,
            len(failures),
            max((h for a, h in failures), default=0),
            sorted(failures, key=lambda pair: pair[1]),
            flush=True,
        )


if __name__ == "__main__":
    run()
