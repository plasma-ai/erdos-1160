"""Check the cofactor-fifteen rank intervals and endpoint inequalities."""

from fractions import Fraction as F


N = 108


def higman(n):
    return F(2 * n**3, 27) - F(4 * n**2, 9) + F(2 * n, 9) - 2


def err(x):
    return F(17, 16) + F(31, 8) * x - F(39, 16) * x**2


def upper_cubic(left, right):
    if right <= F(29, 100):
        x = max(left, min(right, F(1, 4)))
        return x * (1 - 2 * x) / 2
    first = right**2 * (1 - right) / 2
    second = (1 - 2 * left)**2 / (8 * (1 - left))
    return min(F(1, 16), first + second)


def main():
    if F(7, N) < F(1, 16):
        raise ArithmeticError('The later dyadic logarithm bound exceeds the initial allowance.')
    if (2 + F(2, N)) * F(7, N) + F(4, N) != F(979, 5832):
        raise ArithmeticError('The metadata coefficient differs from the proof.')
    for index in range(455):
        left, right = F(index, 1000), F(index + 1, 1000)
        cubic = upper_cubic(left, right)
        if cubic >= F(2, 27):
            raise ArithmeticError(f'There is no cubic saving in rank cell {index}.')
        normalized = N * (cubic - F(2, 27)) + err(right)
        normalized += F(979, 5832) - F(8, 9)
        normalized += (F(37, 9) + 37 * right / 4) / N + F(11, 3 * N**2)
        if normalized >= 0:
            raise ArithmeticError(f'Rank cell {index} has excess exponent {normalized}.')

    small = F(107**3, 8) + F(107**2, 2) + F(13 * 107, 4) + 23
    if small != F(1273805, 8) or higman(132) - small != F(82217, 24):
        raise ArithmeticError('The small-kernel exponent or gap differs from the proof.')
    if higman(N + 6) - N <= F(N**2, 2) + F(17 * N, 4) + 4:
        raise ArithmeticError('The abelian kernel comparison fails at the initial exponent.')
    for d2, d1, c in ((F(55, 182), F(-5031, 364), -39),
                      (F(73, 91), F(-7321, 364), -52)):
        if d2 * 50**2 + d1 * 50 + c <= 25:
            raise ArithmeticError(f'The relative gain at rank 50 is too small for {(d2, d1, c)}.')
    if F(103, 101)**2 >= F(9, 8):
        raise ArithmeticError('The high-rank series exceeds its successive ratio bound.')
    if F(2 * (2 * 50 + 1), 2**25) * 4 >= F(1, 32):
        raise ArithmeticError('The high-rank series exceeds the allotted fraction.')
    print('Verified 455 rank cells and the cofactor-fifteen cutoff m >= 132.')


if __name__ == '__main__':
    main()
