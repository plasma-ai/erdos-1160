"""Rational interval verification for all exponents at least 529."""

from fractions import Fraction as F
from math import isqrt


N = 529
LAMBDA = F(1, isqrt(N))
Q3 = F(2, 27)
Q2 = F(4, 9)
M = F((2 * N + 4) * (N.bit_length() + 1) + 4 * N + 8, N * N)


def upper_sqrt(x):
    scale = 100_000
    return F(isqrt(scale * scale * x.numerator // x.denominator) + 1, scale)


def check_cell(x, X, y, Y, l, full_S, a, b, positive_depth):
    S = min(full_S, 3 * LAMBDA / 2 + upper_sqrt(2 * (Y - a) + LAMBDA**2 / 4))
    if l > S:
        return True
    R = max(0, l - LAMBDA) * max(0, l - 2 * LAMBDA) / 2
    T = min(b, Y - R)
    if T < a:
        return True
    V = max(R, y - T)
    min_excess = N * max(0, V - S * S / 2)
    min_delta = 0
    while min_delta * (min_delta - 1) < 2 * min_excess:
        min_delta += 1
    if not (16 * min_delta <= N):
        raise ArithmeticError('Failed inequality: 16 * min_delta <= N')

    delta = 1 - x - y
    z = max(0, x - S * LAMBDA - delta)
    K = max(0, X - l * R / (2 * LAMBDA))
    saving = max(0, z * z - K * K)
    expense = (X * Y + T * T) / 2 + X * delta - R * R - saving + Q2 + M

    extra3 = 0
    if positive_depth:
        ell = S * LAMBDA * min(1, X + Y) + X * LAMBDA**2 / 2 - x * x / 2
        H = S * Y + LAMBDA * min(1, X + Y) - (x * x - X * LAMBDA**2) / (2 * S)
        if H <= 0:
            expense += min(ell, a * H / LAMBDA - l * l * y)
        elif ell <= 0:
            extra3 = min(T, (Y * Y - V * V) / (2 * Y)) * LAMBDA * H
            expense += ell
        else:
            extra3 = S * LAMBDA * (Y * Y - V * V) / 2 + ell * T

    deficit = Q3 - X * X * min(Y, 1 - X) / 2
    rank_deficit = Q3 - X * X * (1 - X) / 2
    shifted_saving = X * X * min_delta / 2
    plain_passes = deficit >= extra3 and N * (deficit - extra3) >= expense
    shifted_passes = rank_deficit >= extra3 and N * (rank_deficit - extra3) + shifted_saving >= expense
    return plain_passes or shifted_passes


def check_tail():
    rank_steps = 80
    sims_steps = 20
    if not (3 * LAMBDA / 2 + upper_sqrt(2 + LAMBDA ** 2 / 4) < F(3, 2)):
        raise ArithmeticError('Failed inequality: 3 * LAMBDA / 2 + upper_sqrt(2 + LAMBDA ** 2 / 4) < F(3, 2)')
    class_two = 0
    deeper = 0
    for i in range(5 * rank_steps // 8):
        x, X = F(i, rank_steps), F(i + 1, rank_steps)
        rank_max = max(x, min(X, F(1, 2)))
        if N * (Q3 - rank_max * (1 - rank_max) / 2) >= Q2 + M:
            continue
        if not (x * x >= X * LAMBDA * LAMBDA):
            raise ArithmeticError('Failed inequality: x * x >= X * LAMBDA * LAMBDA')
        for j in range(rank_steps - i):
            y, Y = F(j, rank_steps), F(j + 1, rank_steps)
            for k in range(3 * sims_steps // 2):
                l, S = F(k, sims_steps), F(k + 1, sims_steps)
                if l > 3 * LAMBDA / 2 + upper_sqrt(2 * Y + LAMBDA**2 / 4):
                    break
                if not (check_cell(x, X, y, Y, l, S, F(0), F(0), False)):
                    raise ArithmeticError(f'Failed interval check: {(i, j, k)}')
                class_two += 1
                pending = [(F(0), Y, 0)]
                while pending:
                    a, b, subdivisions = pending.pop()
                    if check_cell(x, X, y, Y, l, S, a, b, True):
                        deeper += 1
                        continue
                    if not (subdivisions < 4):
                        raise ArithmeticError(f'Failed interval check: {(i, j, k, a, b)}')
                    middle = (a + b) / 2
                    pending.extend(((a, middle, subdivisions + 1), (middle, b, subdivisions + 1)))
    return class_two, deeper


if __name__ == '__main__':
    class_two, deeper = check_tail()
    print(f'Checked {class_two} class-two and {deeper} deeper intervals for n >= {N}.')
