"""Bound Grassmannian orbits on binary quadratic forms by rational canonical type."""

from fractions import Fraction
from functools import cache
from math import comb, isqrt


@cache
def gl(n):
    size = 1
    for i in range(n):
        size *= (1 << n) - (1 << i)
    return size


@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return 0
    upper = lower = 1
    for i in range(min(k, n - k)):
        upper *= (1 << (n - i)) - 1
        lower *= (1 << (i + 1)) - 1
    return upper // lower


def partitions(n, start=1):
    if not n:
        yield ()
    for j in range(start, n + 1):
        for row in partitions(n - j, j):
            yield (j, *row)


@cache
def irreducibles(e):
    # Exclude the polynomial X from the invertible rational canonical forms.
    num = (1 << e) - sum(
        j * (irreducibles(j) + (j == 1)) for j in range(1, e) if e % j == 0
    )
    return num // e - (e == 1)


def multiply(A, B, limit):
    result = {}
    for (i, c), u in A.items():
        for (j, h), v in B.items():
            if i + j <= limit:
                key = (i + j, c + h)
                result[key] = result.get(key, 0) + u * v
    return result


@cache
def centralizer_masses(n):
    # Sum 1/|C(g)| over classes with a given centralizer-algebra dimension.
    census = {(0, 0): 1}
    for degree in range(1, n + 1):
        count = irreducibles(degree)
        term = {}
        for i in range(1, n // degree + 1):
            for p in partitions(i):
                c = degree * sum(min(s, t) for s in p for t in p)
                size = 1 << c
                for t in set(p):
                    m = p.count(t)
                    size >>= degree * m * (m + 1) // 2
                    for j in range(1, m + 1):
                        size *= (1 << (degree * j)) - 1
                key = (i * degree, c)
                term[key] = term.get(key, 0) + Fraction(1, size)
        power = {(0, 0): 1}
        factor = dict(power)
        for j in range(1, min(count, n // degree) + 1):
            power = multiply(power, term, n)
            for key, v in power.items():
                factor[key] = factor.get(key, 0) + comb(count, j) * v
        census = multiply(census, factor, n)
    result = {c: v for (i, c), v in census.items() if i == n}
    assert sum(result.values()) == 1
    return result


@cache
def orbits(d, fixed, removed, w):
    n = d - fixed
    D = comb(d + 1, 2) - removed
    limit = gaussian(D, w)
    if w < 0 or w > D or n <= 1:
        return limit
    w = min(w, D - w)
    total = Fraction(0)
    trivial = comb(fixed + 1, 2) - removed
    for c, weight in centralizer_masses(n).items():
        # The geometric multiplicity of any eigenvalue on the moving part.
        m = (c + n) // 2 + fixed * isqrt(c) + trivial
        upper = min(limit, 1 << (m * w))
        total += upper * weight
    return total.numerator // total.denominator
