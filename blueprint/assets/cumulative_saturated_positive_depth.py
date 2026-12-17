"""Verify unweighted saturated positive-depth 2-group bounds for n >= 529."""

from fractions import Fraction as F


N = 529
META = F((2 * N + 4) * 11 + 4 * N + 5, N**2)
SIMS = F(3, 2 * N) + F(7, 8 * 23)
MIN_WEIGHT = F(55, 128)
CUBIC = F(2, 27)
HIGH_RANK = F(67, 100)


def check():
    conditions = (
        (23**2 == N, 'square cutoff'),
        (META < F(1, 20), 'metadata ceiling'),
        (11 * F(11 * 10, 2) < F(5, 4) * N, 'large-core Sims rank'),
        (F(23, 162) - F(10, 19 * 12) > F(1, 12), 'middle square saving'),
        (F(66, 100) + F(1, 4 * N) < F(5, 6)**2, 'high Sims square root'),
        (F(3, 2 * N) + F(5, 6 * 23) < F(1, 25), 'high Sims rank'),
        (F(1, 25) + F(1, 2 * N) - HIGH_RANK**2 / 2 < -F(9, 50), 'high breadth'),
        (F(1, 8) + F(3, 100) - F(9, 50) == -F(1, 40), 'small subgroup breadth'),
        (F(2, 27) * N > F(9, 4), 'abelianization defect'),
        (HIGH_RANK / 2 - 2 * HIGH_RANK**2 < -F(14, 25), 'high quadratic term'),
        (F(33, 100)**2 / 2 < F(1, 16), 'high third-layer square'),
        (F(4, 25) < F(1, 5), 'Sims rank relative to the second subgroup'),
        (4 * F(33, 100) + F(5, 4) * F(3, 4) < F(23, 10), 'high square numerator'),
        (F(5, 38) * 4 * F(23, 10)**2 < 3, 'high square remainder'),
        (144 <= F(13, 44) * N, 'small core at Sims rank at most twelve'),
        (F(13, 44 * N) < F(1, 42)**2, 'small core Sims rank'),
        (F(13, 44) < F(3, 10), 'small core Sims square'),
        (F(3, 10) * F(33, 100) + F(1, 42) + F(3, 8 * N) - HIGH_RANK**2 / 2 < -F(1, 10),
         'small core breadth'),
        (F(42, 10) > 4, 'small core integral breadth'),
    )
    for holds, description in conditions:
        if not holds:
            raise ArithmeticError(f'Failed bound for {description}.')

    middle = (
        (F(4489, 80000) + F(3, 32 * 23), F(67, 800) + F(1, 4) + F(1, 32) + F(1, 2) + META, 0, 13),
        (CUBIC, F(1, 32) + F(117, 50) * SIMS + META, F(67, 200), 13),
        (CUBIC, -F(5, 128) + (F(117, 50) + F(65, 38)) * SIMS + META, F(3900, 361) + F(67, 200), 13),
        (CUBIC, F(5561, 10000) + F(9, 128) - F(1, 2) + META, 0, 13),
        (CUBIC, F(5561, 10000) - F(25, 64) + F(9, 128) - F(1, 8) + META, F(67, 100), 11),
    )
    middle = tuple((a, b - MIN_WEIGHT, c, d - 13) for a, b, c, d in middle)
    high = (
        (F(9, 128), F(1, 8) + F(1, 32) + F(1, 4) + F(1, 20), 0, 0),
        (CUBIC, -F(29, 100), F(1, 2), 0),
        (CUBIC, -F(21, 80), 0, 0),
        (CUBIC, F(1, 8) + F(1, 16) + F(1, 20) - F(9, 50) - HIGH_RANK**2, 1, 0),
    )
    for index, (a, b, c, d) in enumerate(middle + high, start=1):
        if a > CUBIC or c < -F(13, 9) or d < -F(58, 27):
            raise ArithmeticError(f'Case {index} lacks the asserted monotonicity.')
        gap = (CUBIC - a) * N**3 - (F(2, 9) + b) * N**2 - (F(13, 9) + c) * N - F(58, 27) - d
        if gap <= 0:
            raise ArithmeticError(f'Case {index} fails at {N}.')
        print(f'Case {index} margin beyond n bits at {N}: {gap}')


if __name__ == '__main__':
    check()
