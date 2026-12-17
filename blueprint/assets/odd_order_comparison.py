"""Compare the sum of the odd-order counts with the power-of-two count for m>=21."""

from fractions import Fraction
from functools import cache
from math import log2

from cohomology_12288 import higman_lower


L = Fraction(84, 53)
M = Fraction(58, 25)
A = 1 / (6 * L**2)
B = 1 / (6 * M**2)


def lower_exponent(m):
    return Fraction(2, 27) * m**3 - Fraction(4, 9) * m**2 + Fraction(2, 9) * m - 2


def leading(t):
    return A * (1 - t)**3 + B * (t**3 + 9 * (1 - t) * t**2)


def derivative(t):
    return -3 * A + 2 * (3 * A + 9 * B) * t - 3 * (A + 8 * B) * t**2


def verify_polynomial_regions():
    assert 3**53 > 2**84 and 5**25 > 2**58
    assert 3 * L >= 2 * M

    # The cubic decreases for t in [0, 1/5].
    assert derivative(Fraction(1, 5)) < 0
    assert 2 * (3 * A + 9 * B) - Fraction(6, 5) * (A + 8 * B) > 0

    # The gap at t=M/m is c3*m^3+c2*m^2+c1*m+c0.
    c3 = Fraction(2, 27) - A
    c2 = 3 * A * M - Fraction(4, 9)
    c1 = Fraction(2, 9) - Fraction(3, 2) - 3 * A * M**2 - 9 * B * M**2
    c0 = A * M**3 + 8 * B * M**3 - 2
    assert c3 > 0 and c2 >= 0
    assert 3 * c3 * 27**2 + 2 * c2 * 27 + c1 > 1
    assert c3 * 27**3 + c2 * 27**2 + c1 * 27 + c0 > 27 + 2

    # Convex hull of Bernstein coefficients on each subinterval.
    cap = 0
    for i in range(2, 10):
        left, right = Fraction(i, 10), Fraction(i + 1, 10)
        span = right - left
        cap = max(cap, leading(left), leading(right),
                  leading(left) + span * derivative(left) / 3,
                  leading(right) - span * derivative(right) / 3)
    assert cap == Fraction(106119869, 1978032000)
    assert cap < Fraction(2, 27)
    assert lower_exponent(27) > cap * 27**3 + Fraction(135, 2) + 2

    # Odd orders coprime to 3, for the finite segment below 27.
    assert B < Fraction(2, 27)
    assert lower_exponent(21) > B * 21**3 + Fraction(105, 2) + 3

    # Prime powers of exponent >=2. Multiply by the number of such powers.
    assert Fraction(1, 8) / L**2 < Fraction(2, 27)
    assert lower_exponent(21) > Fraction(21**3, 8) / L**2 + 21 / L + Fraction(21, 2) + 2

    # The prime orders together with the trivial group.
    assert lower_exponent(21) > 21 + 2


def exponent_words(m, prime_weights, position=0, previous=()):
    if len(previous) > 1:
        yield previous, m
    if position >= len(prime_weights):
        return
    weight = prime_weights[position]
    for exponent in range(1, int(m // weight) + 1):
        yield from exponent_words(m - exponent * weight, prime_weights,
                                  position + 1, previous + (exponent,))


def ceil_fraction(value):
    return -(-value.numerator // value.denominator)


def solvable_upper(exponents, weights):
    @cache
    def recurse(word):
        indices = [i for i, e in enumerate(word) if e]
        if not indices:
            return 1
        if len(indices) == 1:
            i, = indices
            e = word[i]
            return sum(2**ceil_fraction(weights[i] * Fraction(e * d * (e - d), 2))
                       for d in range(1, e + 1))
        total = 0
        for i in indices:
            p_exponent = word[i]
            other_exponents = sum(word) - p_exponent
            for r in range(1, p_exponent + 1):
                a = p_exponent - r
                exponent = a * r * p_exponent // 2 + r*r * other_exponents
                projected = word[:i] + (a,) + word[i + 1:]
                total += recurse(projected) * 2**ceil_fraction(weights[i] * exponent)
        return total

    return recurse(exponents)


def verify_small_exponents():
    primes = (3, 5, 7, 11, 13, 17, 19, 23)
    lower_weights = tuple(Fraction((p**1000).bit_length() - 1, 1000) for p in primes)
    assert sum(lower_weights) > 26
    for m in range(21, 27):
        d = (2 * m + 1) // 3
        numerator, denominator = higman_lower(d, m - d)
        words = 0
        vertices = 0
        peak = (0, (), 0)
        for exponents, residual in exponent_words(m, lower_weights):
            words += 1
            for j in range(1, len(exponents)):
                weights = list(lower_weights[:len(exponents)])
                weights[0] += Fraction(1, 1000)
                weights[j] += residual / exponents[j]
                upper = solvable_upper(exponents, weights)
                vertices += 1
                peak = max(peak, (upper, exponents, j))
        upper, word, vertex = peak
        print('m', m, 'words', words, 'vertices', vertices,
              'peak', log2(upper), word, vertex, 'lower', log2(numerator) - log2(denominator), flush=True)
        assert upper * denominator * 2**(m + 3) < numerator


if __name__ == '__main__':
    verify_polynomial_regions()
    verify_small_exponents()
