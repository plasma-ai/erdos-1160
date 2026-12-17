"""Exact kernel and extension bounds for groups of order 12288."""

from functools import cache
from math import comb, log2, prod


RANK_COUNTS_1024 = (1, 9121, 780707, 8055007, 745221348, 48006401770, 726896356, 2965, 13, 1)
P_CLASS_TWO_1024 = (0, 0, 0, 793395 - 789830 + 1, 387473667 - 8844837 + 1,
                    48452082590 - 754066185 + 1, 49487311927 - 48760467955 + 1,
                    49487367243 - 49487364311 + 1, 13, 0)
assert sum(RANK_COUNTS_1024) == 49487367289


def binomial(n, k):
    return comb(n, k) if n >= k >= 0 else 0


@cache
def abelian_count(n, d, minimum=1):
    if d == 0:
        return int(n == 0)
    return sum(abelian_count(n - x, d - 1, x) for x in range(minimum, n // d + 1))


@cache
def gl(d, q=2):
    return prod(q**d - q**i for i in range(d))


def prime_part(value, prime):
    part = 1
    while value % prime == 0:
        value //= prime
        part *= prime
    return part


def order_three_actions(d):
    return prime_part(gl(d), 3)


@cache
def profiles(n, d, k, elementary_central=False):
    if k == 0:
        return ((1, 0),)
    return tuple(
        (c, first) for c in range(2, k + 2)
        for first in range(1, min(k - c + 2, binomial(d, 2)) + 1)
        if (not elementary_central or (c == 2 and first == k))
        and (c != 2 or k <= (n - d - k + 1) * first)
    )


@cache
def extension_exponent(n, d, k, c, first):
    if k == 0:
        return binomial(d + 1, 2)
    result = []
    for delta in range(2, d + 1):
        gap = binomial(delta, 2) - first
        if gap < 0:
            continue
        r = max(i for i in range(1, delta + 1) if binomial(i, 2) <= gap)
        t = gap - binomial(r, 2)
        exponent = (d - 1) * (n + k) // 2 - k * (d - delta) + d
        exponent -= binomial(delta, 3) - binomial(r, 3) - binomial(t, 2)
        exponent -= sum(max(0, delta - i) for i in range(3, c + 1))
        result.append(exponent)
    assert result
    return max(result)


@cache
def descendant_exponent(n, d, k, c, first, steps):
    if steps == 0:
        return 0
    descendants = [
        descendant_exponent(n + 1, d, k + 1, next_class, next_first, steps - 1)
        for next_class, next_first in profiles(n + 1, d, k + 1)
        if c <= next_class <= c + 1 and first <= next_first <= first + 1
    ]
    if not descendants:
        return 0
    return extension_exponent(n, d, k, c, first) + max(descendants)


@cache
def kernel_count(n, d):
    if d == n:
        return 1
    if d == n - 1:
        return (d // 2 + 1) * 2**d
    bound = sum(abelian_count(j, d) * 2**descendant_exponent(j, d, 0, 1, 0, n-j)
                for j in range(max(10, d), n + 1))
    if d <= 10:
        total = RANK_COUNTS_1024[d - 1]
        for elementary, count in ((True, P_CLASS_TWO_1024[d - 1]),
                                  (False, total - P_CLASS_TWO_1024[d - 1])):
            exponents = [descendant_exponent(10, d, k, c, first, n-10)
                         for k in range(1, 11-d)
                         for c, first in profiles(10, d, k, elementary)]
            if exponents:
                bound += count * 2**max(exponents)
    assert isinstance(bound, int)
    return bound


def gaussian(n, k):
    return prod(2**n-2**i for i in range(k)) // gl(k)


def inversion_pairs(n, d, moving_pairs):
    fixed = d - 2*moving_pairs
    beta_y_fixed = sum(gaussian(fixed, j) * gaussian(fixed - j, j) * gl(j) * 2**(fixed - j)
                       for j in range(fixed//2 + 1))
    moving_involutions = gl(moving_pairs, 4) // gl(moving_pairs)
    return beta_y_fixed * moving_involutions * 2**((fixed+moving_pairs+1)*(n-d))


def higman_lower(d, w):
    numerator = prod(2**binomial(d+1, 2)-2**i for i in range(w))
    denominator = gl(d)*gl(w)
    return numerator, denominator


def bounds_12288():
    normal_sylow = sum(kernel_count(12,d)*(order_three_actions(d)+2**d) for d in range(1,13))
    neither_normal = sum(kernel_count(11,d)*order_three_actions(d)*
                         max(inversion_pairs(11,d,r) for r in range(1,d//2+1))
                         for d in range(2,12))
    return normal_sylow, neither_normal


def main():
    lower_numerator, lower_denominator = higman_lower(9, 5)
    assert lower_numerator > 2**122 * lower_denominator
    normal_sylow, neither_normal = bounds_12288()
    total = normal_sylow + neither_normal
    assert total < 2**122
    print('Largest target lower bound bits',log2(lower_numerator/lower_denominator))
    print('Normal Sylow cases', normal_sylow, log2(normal_sylow))
    print('Neither normal case', neither_normal, log2(neither_normal))
    print('All groups of order 12288 bound', total, log2(total))
    print('Comparison', total*lower_denominator < lower_numerator)
    for n in (11,12,13):
        print('Ranks', n, [(d,round(log2(kernel_count(n,d)),2)) for d in range(1,n+1)])


if __name__ == '__main__':
    main()
