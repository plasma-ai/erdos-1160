"""Check the tighter quotient census for nonsolvable odd-part shells."""

from fractions import Fraction as F
from functools import cache
from math import ceil, factorial

from nonsolvable_large_shells import GAMMA, RHO, higman_floor
from nonsolvable_middle_shells import kernel_bounds, kernel_exponent, log_upper

MIN_SHELL = 11
MIN_EXPONENT = 25
MAX_EXPONENT = 102
SIMPLE_ORDER_LOWER = F(59, 10)


@cache
def band_weight(s):
    socle_types = F(391 * s, 118) + 1
    subgroup_cost = F(0)
    for factors in range(1, 10 * s // 59 + 1):
        permutation_cost = log_upper(factorial(factors)) if factors > 1 else F(0)
        stationary_point = (s - permutation_cost) / 2
        socle_size = min(F(s), max(SIMPLE_ORDER_LOWER * factors, stationary_point))
        subgroup_cost = max(subgroup_cost, (s - socle_size) * (socle_size + permutation_cost))
    base_exponent = F((s - 1)**2, 3) + F(15 * (s - 1), 4) + F(1, 2)
    return 2**max(0, ceil(socle_types + subgroup_cost - base_exponent))


@cache
def quotient_exponent(x):
    return sum(band_weight(s) for s in range(6, x + 1)).bit_length()


@cache
def absolute_exponent(a, b):
    x = a + b
    odd_cubic = max((b - GAMMA)**3 / RHO**2 + GAMMA,
                    RHO + (b - RHO)**3 / GAMMA**2)
    return (F(a**3, 8) + odd_cubic / 8 + (a**2 + b**2 / RHO) / 4
            + F(x**2, 3) + F(7 * x, 2) + F(b, 3) + log_upper(a)
            + quotient_exponent(x))


def fixed_sylow_bound(a, b, kernel):
    total = 0
    for j in range(2, min(a, (16 * b - 15) // 10) + 1):
        n = a - j
        type_cost = min(b + log_upper(n + 1), log_upper(3 * (2**b + 1)) / 2)
        exponent = kernel + absolute_exponent(j, b) + j * a + n * (n + type_cost)
        total += 2**ceil(exponent)
    return total


def main():
    if 2**84 >= 3**53 or 2**9 >= 5**4 or 2**59 >= 60**10:
        raise AssertionError('A logarithm lower bound fails')
    kernels = kernel_bounds()
    cumulative = 0
    last_failure = MIN_SHELL + 1
    passing_gaps = []
    for m in range(MIN_SHELL + 2, MAX_EXPONENT + 1):
        for b in range(MIN_SHELL, m - 1):
            a = m - b
            absolute = 2**ceil(absolute_exponent(a, b))
            sylow = fixed_sylow_bound(a, b, kernel_exponent(a, kernels))
            cumulative += min(absolute, sylow) << (b - 2)
        lower = higman_floor(m)
        if 256 * cumulative >= lower:
            last_failure = m
        elif m >= MIN_EXPONENT:
            passing_gaps.append((lower.bit_length() - cumulative.bit_length(), m))
    if last_failure >= MIN_EXPONENT:
        raise AssertionError(f'The large-shell comparison fails at m={last_failure}')
    gap, m = min(passing_gaps)
    print('Last failed comparison exponent', last_failure)
    print(f'Least integral bit-length gap {gap} at m={m}')


if __name__ == '__main__':
    main()
