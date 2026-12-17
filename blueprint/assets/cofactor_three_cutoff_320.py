"""Exact comparison fractions for all cofactor-three groups from m=320."""

from fractions import Fraction as F

from solvable_cofactors_9_15 import higman


def check():
    n = 265
    if not (F(4, 9) > F(8, 3 * n) + F(74, 27 * n**2)):
        raise ArithmeticError('F(4, 9) > F(8, 3 * n) + F(74, 27 * n**2)')
    if not (F(2, 3) - F(55, 128) > F(13, 9 * n) + F(46, 3 * n**2)):
        raise ArithmeticError('F(2, 3) - F(55, 128) > F(13, 9 * n) + F(46, 3 * n**2)')
    if not (F(2, 27) > F(11, 3 * n**2) + F(101, 27 * n**3)):
        raise ArithmeticError('F(2, 27) > F(11, 3 * n**2) + F(101, 27 * n**3)')
    if not (F(2, 27) > F(5, 18 * n) + F(22, 9 * n**2) + F(49, 3 * n**3)):
        raise ArithmeticError('F(2, 27) > F(5, 18 * n) + F(22, 9 * n**2) + F(49, 3 * n**3)')
    if not (F(529, 100) >= 5):
        raise ArithmeticError('F(529, 100) >= 5')

    rank = 166
    if not (rank - 1 < F(5 * n, 8) < rank):
        raise ArithmeticError('rank - 1 < F(5 * n, 8) < rank')
    if not (-F(2 * rank, 5) + F(61, 4) < -9):
        raise ArithmeticError('-F(2 * rank, 5) + F(61, 4) < -9')
    if not (-F(4 * rank, 5) + F(45, 4) < -9):
        raise ArithmeticError('-F(4 * rank, 5) + F(45, 4) < -9')
    if not (F(rank + 1, 2 ** (rank - 7)) < F(1, 128)):
        raise ArithmeticError('F(rank + 1, 2 ** (rank - 7)) < F(1, 128)')
    if not (3 * F(1, 128) < F(1, 32)):
        raise ArithmeticError('3 * F(1, 128) < F(1, 32)')

    if not (2 * n**2 < 2**20):
        raise ArithmeticError('2 * n**2 < 2**20')
    small = F((n - 1)**3, 8) + F((n - 1)**2, 2) + 33
    if not (small == 2334849):
        raise ArithmeticError('small == 2334849')
    cutoff = 320
    if not (higman(cutoff) - small > 6):
        raise ArithmeticError('higman(320) - small > 6')
    budget = F(9, 2 ** (n - 1)) + F(4, 63) + F(1, 32) + F(1, 64)
    if budget >= F(1, 8):
        raise ArithmeticError('F(9, 2 ** (n - 1)) + F(4, 63) + F(1, 32) + F(1, 64) < F(1, 8)')
    print(f"All cofactor-three groups below g(2^m)/8 for m >= {cutoff}. Low-order gap {higman(cutoff)-small} bits.")
    return cutoff, budget


if __name__ == "__main__":
    check()
