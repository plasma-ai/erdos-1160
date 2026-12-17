"""Check the small-prime comparison from m=63."""

from fractions import Fraction as F
from math import ceil
from pathlib import Path

import sys

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import Checker, evidence_parser


def higman(n):
    return F(2 * n**3, 27) - F(4 * n**2, 9) + F(2 * n, 9) - 2


def main():
    evidence_parser(__doc__, quick=False).parse_args()
    checker = Checker()
    checker.check('Moving degrees for 11 and 13', all(
        pow(2, r, q) == 1 and pow(2, r, q*q) != 1
        and all(pow(2, k, q) != 1 for k in range(1, r))
        for q, r in ((11, 10), (13, 12))
    ))
    checker.check('Valuation bound on odd automorphisms', F(11, 10) * F(4, 10) <= F(1, 2))
    checker.check('Semilinear quadratic losses absorb linear terms', F(9, 2) >= 2 and F(3*9, 4) >= F(9, 2))
    n = 57
    checker.check('Abelian low-rank count', n + F(n**2, 2) + 13 < higman(n+3) - n)
    checker.check('Shift for order-four quotient action', higman(n+5) - higman(n+3) > F(n**2, 4))
    d = 36
    checker.check('Minimum relative rank', d - 1 < F(5*n, 8) < d)
    checker.check('Dimension for the central extension', F(d*(d+1), 2) >= F(6*d, 5) + 5)
    checker.check('Normal relative gain', F(d, 2) - F(41, 10) - F(10, d) > 1)
    checker.check('Nonnormal relative gain', F(2*d, 5) - F(18, 5) - F(12, d) > 1)
    checker.check('Order-four relative correction', F(d*d, 2) - F(d, 2) - F(6*d, 5) - 9 > 0)
    checker.check('Geometric contributions', F(30, 2**(n-1)) + 10*F(d+2, 2**(d-1)) < F(1, 16))

    path = Path(__file__).resolve().parent / 'unweighted_finite_kernels.tsv'
    rows = dict(tuple(map(int, line.split()[:2])) for line in path.read_text().splitlines())
    small = []
    for k in range(n):
        crude = F(k**3, 8) + k.bit_length()
        upper = min(crude, F(rows[k], 4)) if k in rows else crude
        small.append(ceil(upper + F(3*k*k, 4) + 13))
    checker.check('Small-order peak and number of terms', max(small) <= 16283 and 10 * len(small) < 2**10)
    checker.check('Small-order gap at m=63', higman(63) - max(small) - 10 >= 477)
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
