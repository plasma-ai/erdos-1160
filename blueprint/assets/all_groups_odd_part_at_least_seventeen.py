"""Verify the numerical comparisons for odd parts at least seventeen."""

from fractions import Fraction as F


def higman(m):
    return F(2 * m**3, 27) - F(4 * m**2, 9) + F(2 * m, 9) - 2


def quotient_bound(b):
    return F(9, 16) * b**3 + 9 * b**2 + 25 * b


def small_sylow_bound(b):
    return F(264**3, 8) + 264**2 + 264 * (b + 9) + quotient_bound(b) + b + 18


CUTOFF = 328


def main():
    rho = F(84, 53)
    if 2**84 >= 3**53:
        raise ArithmeticError('The lower bound for the logarithm of three fails.')
    if F(64, 125) + 1 / (8 * rho**2) >= F(9, 16):
        raise ArithmeticError('The quotient cubic coefficient exceeds its allowance.')
    if (F(5, 6) + F(9, 20)) * F(13, 5)**2 >= 9:
        raise ArithmeticError('The quotient quadratic coefficient exceeds its allowance.')
    if F(17, 2) * F(13, 5) + 2 >= 25:
        raise ArithmeticError('The quotient linear coefficient exceeds its allowance.')
    if 265**2 >= 2**18 or 265 >= 2**9:
        raise ArithmeticError('The small Sylow parameter count exceeds its allowance.')
    small_bits = 5
    small = small_sylow_bound(104)
    if small != 3132298 or small >= higman(351) - small_bits:
        raise ArithmeticError('The small Sylow order comparison fails at m=351.')
    gap = min(higman(m) - small_sylow_bound((3 * m + 15) // 16)
              for m in range(CUTOFF, 351))
    if gap <= small_bits:
        raise ArithmeticError(f'The small-order margin on 328..350 is only {gap}.')
    threshold = F(3, 16)
    cubic = max(((1 - threshold)**3 + threshold**3 / rho**2) / 8,
                1 / (8 * rho**2))
    m = CUTOFF
    absolute_bits = 5
    large_odd_margin = ((F(2, 27) - cubic) * m - F(23, 18) - F(9, 20)
                        - F(167, 18 * m) - F(2 + absolute_bits, m**2))
    if large_odd_margin <= 0 or F(2, 27) - cubic <= F(1, 10 * m):
        raise ArithmeticError(f'The normalized large odd-part comparison fails at m={m}.')
    if 104 <= F(3 * 531, 16):
        raise ArithmeticError('The large odd-part cutoff fails to cover the end of the finite interval.')
    print('Small-order exponent gap on 328..350', gap)

    a = 265
    d = 166
    r = F(8, 5)
    if (a + 1)**6 >= 2**53 or F(53, 6) != F(a, 30):
        raise ArithmeticError('The logarithm at the initial Sylow exponent exceeds its allowance.')
    if r * d + 1 >= 2**9 or F(d, 18) < 9:
        raise ArithmeticError('The logarithm at the initial high rank exceeds its allowance.')
    if F(d * (d + 1), 2) <= 2 * (r - 1) * d + 104:
        raise ArithmeticError('The Frattini extension dimension is insufficient at the initial high rank.')
    for b in (8, 104):
        low_leading = F(2 * (b - 3), 9) - F(31, 30)
        low = low_leading * a**2 - a * b - quotient_bound(b)
        high_leading = F(b, 2) - 1 - r**2 - r / 18
        high = (high_leading * d**2 + b * (F(5, 2) - 3 * r) * d
                - b**2 - quotient_bound(b))
        if low_leading <= 0 or low <= 0:
            raise ArithmeticError(f'The low-rank comparison fails at b={b}.')
        if high_leading <= 0 or high <= b * d:
            raise ArithmeticError(f'The high-rank comparison fails at b={b}.')
        print(b, 'endpoint margins across the ranks', low, high - b * d)

    for b in range(5, 8):
        j = 8 * b // 5
        c = F(j * (j - 3), 2)
        low_leading = F(2 * (b - 3), 9) - F(1, 4) - F(1, 30)
        low = (low_leading * a**2 - (13 * c / 16 + F(5 * j, 8) + b) * a
               - c**2 / 4 - quotient_bound(b))
        high_leading = F(b, 2) - (r + 1)**2 / 4 - r / 18
        high = (high_leading * d**2 + (b * (F(5, 2) - 3 * r) - 2 * j
                - (r + 1) * c / 2) * d - b**2 - c**2 / 4 - quotient_bound(b))
        if low_leading <= 0 or low <= 0:
            raise ArithmeticError(f'The low-rank small quotient comparison fails at b={b}.')
        if high_leading <= 0 or high <= b * d:
            raise ArithmeticError(f'The high-rank small quotient comparison fails at b={b}.')
        print(b, 'small quotient margins across the ranks', low, high - b * d)

    saturated = F(2 * a**3, 27) - F(4 * a**2, 9) - 1 + F(55 * a**2, 128) + 13
    if higman(a + 3) - a <= saturated or F(2, 3) - F(55, 128) <= 0:
        raise ArithmeticError('The saturated low-rank weighted comparison fails.')
    if higman(a + 3) - a <= a + F(a**2, 2) + 13:
        raise ArithmeticError('The abelian low-rank weighted comparison fails.')
    low_rank = F(1, 32)
    high_rank = F(1, 32)
    if F(3, 2**160) >= low_rank:
        raise ArithmeticError('The low-rank series exceeds the allotted fraction.')
    if F(d + 2, d + 1) / 2**5 >= F(1, 4):
        raise ArithmeticError('The high-rank series exceeds its successive ratio bound.')
    if 2 * F(d + 1, 2**(5 * (d - 1))) * F(4, 3) >= high_rank:
        raise ArithmeticError('The high-rank series exceeds the allotted fraction.')
    print('Exact comparisons passed')
    # The three Sylow cases apply throughout. The absolute estimate covers
    # the remaining odd parts through m = 531.
    return F(1, 2**small_bits) + low_rank + high_rank, F(1, 2**absolute_bits)


if __name__ == '__main__':
    main()
