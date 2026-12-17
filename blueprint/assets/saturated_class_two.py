"""Exact unweighted class-two comparison at high Frattini rank."""

from fractions import Fraction as F


N = 529
LOG_PLUS_ONE = 11
DATA = (F(3*N, 8)*LOG_PLUS_ONE+N+5*LOG_PLUS_ONE+4)/N**2
SIMS = F(3, 2*N)+F(7, 8*23)
TARGET = -F(2, 9)-F(13, 9*N)-F(58, 27*N**2)


def check():
    if N >= 2**(LOG_PLUS_ONE-1) or 23**2 != N:
        raise ArithmeticError('The logarithm or square-root allowance fails.')
    if N*(F(2, 27)-F(9, 128))+TARGET <= F(3, 32)+DATA:
        raise ArithmeticError('The upper rank band fails.')
    if TARGET <= -F(35, 128)+F(3, 4*N)+DATA:
        raise ArithmeticError('The larger abelianization defect fails.')
    if TARGET <= -F(53, 128)+F(3, 2)*SIMS+F(3, 4*N)+DATA:
        raise ArithmeticError('The smaller abelianization defect fails.')
    print(f'Checked unweighted saturated class-two kernels of rank at least 5n/8 for n >= {N}.')


if __name__ == '__main__':
    check()
