"""Check the fixed odd-part cutoff for all groups and for nonsolvable groups."""

from fractions import Fraction as F


ABSOLUTE_BITS = 4


def absolute_margin(m):
    theta = F(353, 5000)
    if F(17, 100) * F(83, 100) / 2 >= theta:
        raise ArithmeticError('The low-rank cubic coefficient exceeds the bound.')
    if 1 - 14 * theta - 3 * theta**2 >= 0:
        raise ArithmeticError('The quadratic discriminant is nonnegative.')
    if F(4, 5)**3 / 8 + F(1, 5)**3 / 18 >= theta:
        raise ArithmeticError('The large odd-part cubic endpoint exceeds the bound.')
    if F(2, 27) - theta <= F(1, 10 * m):
        raise ArithmeticError(f'The normalized absolute margin may decrease at m={m}.')
    return (F(2, 27) - theta) * m - F(23, 18) - F(1, 2) - F(167, 18 * m) - F(2 + ABSOLUTE_BITS, m**2)


def endpoint_margins(b, nonsolvable):
    r = F(100, 17)
    beta = 1 / (8 * F(84, 53)**2)
    d = 2 * b - 1
    common = F(1, 2) - beta / 4 - (1 + r**2 + r / 20) / b
    leading_zero = common - F(1, 1000)
    leading_upper = common - F(16, 125) - F(169, 25000)
    if min(leading_zero, leading_upper) <= 0:
        raise ArithmeticError(f'A relative margin has nonpositive leading coefficient at b={b}.')
    eta = F(8, 5) * (2 * r - F(9, 5)) * (1 - F(1, b))
    zero = leading_zero * d**2 - (3 * r - 2 + F(5, 12)) * d - F(23, 2)
    upper = leading_upper * d**2 - (3 * r - 2 + F(121, 60) - eta) * d - F(251, 10)
    if nonsolvable:
        upper += (F(7, 10) - 3 * (2 * r - 1) / (2 * b)) * d - F(3, 2) - F(9, 4 * b)
    return zero - F(d, 16), upper - F(d, 16)


def main():
    if absolute_margin(532) <= 0:
        raise ArithmeticError('The absolute comparison fails at m=532.')
    if (F(100, 17) * 207 + 1)**3 >= 2**31 or F(13 * 207, 10)**4 >= 2**33:
        raise ArithmeticError('A logarithm at the initial rank exceeds its allowance.')
    if 2**84 >= 3**53 or 15**4 <= 2**15:
        raise ArithmeticError('A lower bound on the logarithm of an odd part fails.')
    if F(36, 25) - F(27, 20 * 103) <= F(7, 5):
        raise ArithmeticError('The nonsolvable cubic saving is too small.')
    for b, nonsolvable in ((105, False), (104, True)):
        margins = endpoint_margins(b, nonsolvable)
        if min(margins) <= 0:
            raise ArithmeticError(f'The relative comparison fails at b={b} with margins {margins}.')
        print(f'Initial rank margins at b={b}', *(str(margin) for margin in margins))
    if F(207, 16) - 1 < F(207, 32):
        raise ArithmeticError('The initial gain cannot pay for the odd-part choices.')
    relative = F(1, 16)
    if 2 * F(5 * 207 + 1, 2**(3 * 207)) * F(4, 3) >= relative:
        raise ArithmeticError('The relative series exceeds the allotted fraction.')
    print('Exact fixed odd-part comparisons passed.')
    return F(1, 2**ABSOLUTE_BITS) + relative


if __name__ == '__main__':
    main()
