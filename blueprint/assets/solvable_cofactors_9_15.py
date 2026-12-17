"""Exact comparisons for solvable odd cofactors nine and fifteen."""

from fractions import Fraction as F

from middle_solvable_rank_split import BITS, summed, upper_int
from middle_solvable_shells import kernel_bounds


def higman(k):
    return F(2 * k**3, 27) - F(4 * k**2, 9) + F(2 * k, 9) - 2


def check_finite():
    bounds = kernel_bounds()
    if not set(range(19, 265)) <= bounds.keys():
        raise ArithmeticError('The finite kernel table does not cover all required sizes')

    sizes = []
    for a in range(265):
        elementary = F(a**3, 8) + a.bit_length()
        pure = min(bounds.get(a, elementary), elementary)
        terms = []
        for d in range(a + 1):
            absolute = F((a + d + 1)**2, 4) + 8 * a.bit_length() + 9
            w = a - d
            dimension = d * (d + 1) // 2
            relative = 4 * (dimension - 2 * w - 4) - absolute - 2 * d
            if d >= 20 and a <= 2 * d and dimension >= 2 * w + 4 and relative >= d:
                continue
            exponent = min(pure, F(a * d * w, 2)) + absolute
            terms.append(upper_int(BITS * exponent))
        sizes.append(summed(terms))

    least_gap = min(higman(m) - F(summed(sizes[:m - 3]), BITS) for m in range(99, 269))
    if least_gap <= 6:
        raise ArithmeticError(f'The finite absolute fraction exceeds its budget: {least_gap}')
    if F(22, 2**19) >= F(1, 128):
        raise ArithmeticError('The finite relative fraction exceeds its budget')
    print(f'Least finite gap after summation is {least_gap} bits from m=99.')


def check_tail():
    a = 265
    d = 150
    strict_error = F(105, 64) + F(16, a) + F(1, 2) + F(1, 10) + F(3, 5)
    abelian_cost = a + F((2 * a + 1)**2, 4) + F(a, 2) + 9
    conditions = (
        ('Quotient census', 2 + 16**2 + 8**2 < 2**9),
        ('Sylow exponent logarithm', (a + 1)**16 < 2**a),
        ('Low-rank multiplier', F(9*a*a, 16) + F(5*a, 4) + F(37, 4) <= F(3*a*a, 5)),
        ('Low-rank saturated comparison',
         F(4, 9) - (F(3, 5) - F(4, 9)) > F(7, 9*a) + F(67, 27*a*a)),
        ('Low-rank strict metadata',
         a**10 < 2**81 and (2 + F(2, a))*F(81, 10*a) + F(4, a) < F(1, 10)),
        ('Low-rank strict comparison', (F(2, 27) - F(1, 16))*a > strict_error),
        ('Higman comparison with the leading cubic',
         F(4, 9) > F(7, 9*a) + F(94, 27*a*a)),
        ('Saturated middle-rank comparison',
         F(2, 3) - F(55, 128) > F(13, 9*a) + F(46, 3*a*a)),
        ('Middle-rank weight comparison',
         F(211*a*a, 1024) + F(41*a, 32) - F(15, 4)
         < F(2*a*a, 9) + F(2*a, 3) - F(4, 27)),
        ('Middle-rank weight difference increases',
         2*(F(2, 9) - F(211, 1024))*a > F(41, 32) - F(2, 3)),
        ('Abelian contribution', F(2, 27)*a > abelian_cost / a**2),
        ('First high rank', d - 1 < F(9*a, 16) < d),
        ('Central extension dimension', F(d*(d + 1), 2) >= F(14*d, 9) + 4),
        ('High-rank logarithm', F(16*d, 9) + 1 < 2**9),
        ('High-rank relative gain',
         F(23*d*d, 324) - F(137*d, 18) - F(12*d, 25) - F(101, 4) >= d),
        ('High-rank relative gain increases faster than d',
         F(46*d, 324) > F(137, 18) + F(12, 25) + 1),
        ('Uniform kernel fractions', F(5, 2**264) + F(d + 2, 2**(d - 1)) < F(1, 128)),
    )
    for label, valid in conditions:
        if not valid:
            raise ArithmeticError(label)


def check():
    check_finite()
    check_tail()
    if F(1, 64) + 2*F(1, 128) != F(1, 32):
        raise ArithmeticError('Combined odd-part-nine/fifteen fraction')


if __name__ == '__main__':
    check()
