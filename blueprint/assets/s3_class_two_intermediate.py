"""Verify the weighted class-two estimates at the start of the tail."""

from fractions import Fraction as F


N = 128
M = (F(3, 8) * N * 8 + N + 5 * 8 + 4) / N**2
BOUNDS = (
    (F(5, 32) - F(1089, 10000) + F(67, 50) * (F(3, 256) + F(7, 88)) + M,
     F(33, 50), 12),
    (F(5561, 10000) - F(25, 64) - F(1089, 10000) + M, F(53, 20), 2),
    (F(5561, 10000) - F(75, 128) + M, F(201, 200), 10),
)


def check():
    for case, (quadratic, linear, constant) in enumerate(BOUNDS, start=1):
        difference = F(2, 9) - quadratic
        if difference <= 0:
            raise ArithmeticError(f'Class-two case {case} lacks a positive quadratic deficit.')
        margin = difference * N - F(13, 9) - linear - (F(10, 3) + constant) / N
        if margin <= 0:
            raise ArithmeticError(f'Class-two case {case} misses the required margin at {N}.')
        print('Margin divided by n beyond the requested n-bit gap:', margin)


if __name__ == '__main__':
    check()
