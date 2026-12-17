"""Joint absolute and relative counts at odd parts nine and fifteen."""

from fractions import Fraction as F
from pathlib import Path

from simple_orders import simple_orders


CUTOFF = 99


def higman(m):
    return F(2*m**3 - 12*m**2 + 6*m - 54, 27)


def cost(a, d):
    return 9 + F((a + d + 4)**2, 4)


def gain(a, d):
    return 4 * (d*(d+1)/2 - 2*(a-d) - 4) - cost(a, d) - 3*d


def table(name, last):
    rows = Path(__file__).with_name(name).read_text().splitlines()
    bounds = {}
    for row in rows:
        a, value, *_ = map(int, row.split())
        bounds[a] = F(value, 4)
    if len(rows) != len(bounds) or bounds.keys() != set(range(19, last+1)):
        raise ArithmeticError(f'Incomplete or repeated kernel bounds in {name}')
    return bounds


def check_finite():
    ordinary = table('unweighted_finite_kernels.tsv', 336)
    refined = table('unweighted_map_depth_finite_kernels.tsv', 140)
    gaps = []
    for a in range(265):
        lower = higman(max(CUTOFF, a+4)) // 1
        for d in range(a+1):
            if d >= 20 and a <= 2*d and gain(a, F(d)) >= 0:
                continue
            rank = F(a*d*(a-d), 2)
            bound = min(rank, ordinary.get(a, rank), refined.get(a, rank))
            gaps.append((lower - bound - cost(a, d), a, d))
    if len(gaps) != 20572 or min(gaps) != (F(1931, 4), 95, 56):
        raise ArithmeticError('Unexpected absolute cells or minimum margin')
    if len(gaps) >= 2**18 or min(gaps)[0] <= 464 + 18:
        raise ArithmeticError('The finite absolute sum exceeds its budget')


def margins(a):
    # Each expression has degree at most three in a.
    low, high = a/6, 57*a/100
    target = higman(a+4) - a
    yield gain(a, high) - 434
    yield target - a*low*(a-low)/2 - cost(a, low)
    for d in (low, high):
        yield higman(a+4) - higman(a+3) + a*d - d*d/2 + 13 - cost(a, d)
    yield target - (2*a**3/27 - 4*a*a/9 - 1) - cost(a, high)
    yield target - a - cost(a, high)


def check():
    candidates = [(n, outer) for n, outer in simple_orders()
                  if n <= 30720 and n // (n & -n) == 15]
    if candidates != [(60, 2)] or 2 + 16**2 + 8**2 + 2 >= 2**9:
        raise ArithmeticError('Unexpected quotient census')
    check_finite()
    # Nonnegative forward differences at 265 give nonnegative
    # coefficients in the binomial basis for every integer a >= 265.
    for values in zip(*(margins(F(a)) for a in range(265, 269))):
        if values[0] <= 0:
            raise ArithmeticError('Insufficient initial margin')
        while len(values) > 1:
            values = [y-x for x, y in zip(values, values[1:])]
            if values[0] < 0:
                raise ArithmeticError('Negative forward difference')
    # Sum (d+1)/2^d from d=20 and 4(a+1)/2^a from a=265.
    budget = F(22, 2**19) + F(1, 2**464) + F(4*267, 2**264)
    if budget >= F(1, 256):
        raise ArithmeticError('Combined odd-part budget exceeded')
    print('Odd parts 9 and 15: 20572 absolute cells, minimum gap 1931/4 bits at (95, 56).')
    return budget


if __name__ == '__main__':
    check()
