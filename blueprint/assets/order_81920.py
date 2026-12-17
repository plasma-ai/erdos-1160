"""Bound groups of order 81920 via the prime-index Sylow coset action."""

from cohomology_12288 import gaussian, gl, prime_part
from screen_131072 import kernels


def bound():
    normal_sylow = sum(
        kernels(14, d) * (4**d + prime_part(gl(d), 5))
        for d in range(1, 15)
    )
    neither_normal = 0
    for quotient_exponent in (1, 2):
        n = 14 - quotient_exponent
        for d in range(4, n + 1):
            odd_actions = prime_part(gl(d), 5)
            for a in range(1, d // 4 + 1):
                fixed = d - 4 * a
                fixed_actions = gl(fixed)
                if quotient_exponent == 1:
                    fixed_actions = sum(
                        gaussian(fixed, j) * gaussian(fixed - j, j) * gl(j)
                        for j in range(fixed // 2 + 1)
                    )
                moving_actions = gl(a, 16)
                lifts = 2**((fixed + a + 1) * (n - d) + fixed)
                neither_normal += (
                    2**(quotient_exponent - 1) * kernels(n, d) * odd_actions
                    * fixed_actions * moving_actions * lifts
                )
    return normal_sylow + neither_normal


if __name__ == '__main__':
    upper_bound = bound()
    assert upper_bound < 2**221
    print('Order 81920 upper bound', upper_bound)
