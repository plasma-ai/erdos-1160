"""Check nonsolvable counts for odd-part shells with b at least 11."""

from fractions import Fraction as F
from functools import cache
from math import ceil

from cohomology_12288 import higman_lower
from nonsolvable_middle_shells import kernel_bounds, kernel_exponent, log_upper

RHO = F(84, 53)
GAMMA = F(9, 4)
MIN_SHELL = 11
MIN_EXPONENT = 44
MAX_EXPONENT = 102


@cache
def absolute_exponent(a, b):
    x = a + b
    odd_cubic = max((b - GAMMA)**3 / RHO**2 + GAMMA,
                    RHO + (b - RHO)**3 / GAMMA**2)
    return (F(a**3, 8) + odd_cubic / 8 + (a**2 + b**2 / RHO) / 4
            + (F(1, 4) + log_upper(x) / 20) * x**2
            + F(37 * x, 6) + F(8, 3) + log_upper(x))


def fixed_sylow_bound(a, b, kernel):
    total = 0
    for j in range(2, min(a, (16 * b - 15) // 10) + 1):
        n = a - j
        type_cost = min(b + log_upper(n + 1), log_upper(3 * (2**b + 1)) / 2)
        exponent = kernel + absolute_exponent(j, b) + j * a + n * (n + type_cost)
        total += 2**ceil(exponent)
    return total


def higman_floor(m):
    return max(num // den for num, den in (higman_lower(d, m - d)
               for d in range(2 * m // 3 - 2, 2 * m // 3 + 3)))


def main():
    if 2**84 >= 3**53 or 2**9 >= 5**4:
        raise AssertionError('The two odd-prime logarithm lower bounds fail')
    kernels = kernel_bounds()
    cumulative = 0
    failures = []
    passing_gaps = {}
    for m in range(MIN_SHELL + 2, MAX_EXPONENT + 1):
        for b in range(MIN_SHELL, m - 1):
            a = m - b
            absolute = 2**ceil(absolute_exponent(a, b))
            sylow = fixed_sylow_bound(a, b, kernel_exponent(a, kernels))
            cumulative += min(absolute, sylow) << (b - 2)
        lower = higman_floor(m)
        if 256 * cumulative >= lower:
            failures.append(m)
        else:
            passing_gaps[m] = lower.bit_length() - cumulative.bit_length()
    last = max(failures, default=MIN_SHELL + 1)
    if last >= MIN_EXPONENT:
        raise AssertionError(f'The large-shell comparison fails at m={last}')
    print('Last failed comparison exponent', last)
    print('Least integral bit-length gap after last failure',
          min(passing_gaps[m] for m in range(MIN_EXPONENT, MAX_EXPONENT + 1)))


if __name__ == '__main__':
    main()
