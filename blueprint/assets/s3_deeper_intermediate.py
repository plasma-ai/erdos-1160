"""Check the uniform weighted inequalities for the positive-depth middle band."""

from fractions import Fraction as F


N = 529
META = F((2 * N + 4) * 11 + 4 * N + 5, N**2)
SIMS = F(3, 2 * N) + F(7, 8 * 23)


def check():
    checks = (
        (23**2 == N, 'square root of the cutoff'),
        (F(3, 4) + F(1, 4 * N) < F(7, 8)**2, 'square root in the Sims rank estimate'),
        (23 * SIMS < 1, 'Sims rank bound in terms of the square root of n'),
        (F(4, 23) < F(1, 5), 'Sims rank relative to the second subgroup'),
        (SIMS + F(67, 200 * N) - F(25, 128) < -F(1, 8), 'negative breadth coefficient'),
        (F(13, 12) * F(67, 100) < 1, 'monotonicity in the second subgroup order'),
        (all((4 - F(35, 12) * d)**2 < 13 * (1 - d) for d in (F(5, 8), F(67, 100))),
         'endpoint bounds for the completed square'),
        (F(23, 162) - F(5, 57) > F(1, 20), 'quadratic deficit for a large core'),
        (F(2, 27) * N > F(67, 40), 'cubic loss from the abelianization defect'),
        (F(144, N) < F(11, 40), 'small-core bound for Sims ranks at most twelve'),
        (F(67, 25) * F(13, 12 * 11) < F(11, 40), 'small-core bound for larger Sims ranks'),
        (F(11, 40 * N) < F(1, 43)**2, 'small-core Sims rank relative to n'),
        (F(11, 40) * F(3, 8) + F(1, 43) + F(67, 200 * N) - F(25, 128) < -F(1, 16),
         'small-core breadth saving'),
        (43 * (F(33, 100) - F(11, 80) - F(1, N)) > 8, 'minimum small-core breadth'),
    )
    for holds, description in checks:
        if not holds:
            raise ArithmeticError(f'Failed bound for {description}.')

    cases = (
        (F(4489, 80000) + F(3, 32 * 23), F(67, 800) + F(1, 4) + F(1, 32) + F(1, 2) + META, 0, 13),
        (F(2, 27), F(1, 32) + F(117, 50) * SIMS + META, F(67, 200), 13),
        (F(2, 27), -F(5, 128) + (F(117, 50) + F(65, 38)) * SIMS + META,
         F(6500, 361) + F(67, 200), 13),
        (F(2, 27), F(5561, 10000) + F(9, 128) - F(1, 2) + META, 0, 13),
        (F(2, 27), F(5561, 10000) - F(25, 64) + F(9, 128) - F(1, 8) + META, F(67, 100), 11),
    )
    for case, (cubic, quadratic, linear, constant) in enumerate(cases, start=1):
        if cubic > F(2, 27):
            raise ArithmeticError(f'Positive-depth case {case} has excess cubic growth.')
        adjusted_quadratic = F(2, 9) - quadratic + (F(2, 27) - cubic) * N
        if adjusted_quadratic <= 0:
            raise ArithmeticError(f'Positive-depth case {case} lacks a positive quadratic deficit.')
        margin = adjusted_quadratic * N - F(13, 9) - linear - (F(10, 3) + constant) / N
        if margin <= 0:
            raise ArithmeticError(f'Positive-depth case {case} misses the required margin at {N}.')
        print('Margin divided by n beyond the requested n-bit gap:', margin)


if __name__ == '__main__':
    check()
