"""Verify the finite inequalities in the explicit class-two bound."""

from fractions import Fraction


def leading(m):
    return Fraction(2, 27) * m**3 - Fraction(4, 9) * m**2


def exponent(n, w):
    m = n + w
    return n * (n + 1) * w // 2 - w**2 + 2 + m.bit_length()


def main():
    balanced_small = [(n, w) for n in range(1, 14)
                      for w in range((n + 3) // 4, 3 * n // 4 + 1)]
    assert len(balanced_small) == 48
    very_small = [(n, m - n) for m in range(1, 6) for n in range(1, m + 1)]
    for n, w in balanced_small + very_small:
        m = n + w
        assert exponent(n, w) <= leading(m) + 10 * m

    left = Fraction(35, 72)**2 / (4 * Fraction(34, 3375))
    right = Fraction(169, 441)**2 / (4 * Fraction(38, 9261))
    assert left < 6 and right < 9
    print('Exact checks passed for the class-two constant C_H = 10')


if __name__ == '__main__':
    main()
