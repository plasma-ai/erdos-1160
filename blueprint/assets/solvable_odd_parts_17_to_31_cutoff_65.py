"""Verify the solvable odd-part 17 to 31 comparison from m=65."""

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
    census = 25 + 23 + 6 * (1 + 32**3) + 6 * 5 * 32**3 + 5 * 2 * 16**4 * 48 * 9
    checker.check('Quotient census', census < 2**31)
    correction = max(F(r * (2*j - 1 - r), 2) - j for j in range(6) for r in range(min(3, j) + 1))
    checker.check('Coinvariant correction', correction == 4)
    a = 57
    checker.check('Abelian low-rank bound', a + F(a**2, 2) + 13 < higman(a + 3) - a)
    for x in (F(0), F(5, 8)):
        quadratic = F(4, 9) - (F(1, 4) - x/2 + 3*x*x/4)
        linear = F(16, 9) - 5*x - F(21, 4)*(1+x)
        constant = F(16, 27) - F(729, 16)
        checker.check(f'Weighted comparison at x={x}', quadratic*a*a + linear*a + constant > 0)
        checker.check(f'Monotone weighted comparison at x={x}', quadratic > 0 and 2*quadratic*a + linear > 0)

    d = 36
    checker.check('Minimum high rank', d - 1 < F(5*a, 8) < d)
    checker.check('Central extension dimension', F(d*(d+1), 2) >= F(6*d, 5) + 5)
    checker.check('Monotone normalized high-rank gain', F(81*d, 100) - F(503, 20) - F(1337, 16*d) > 1)
    checker.check('Geometric kernel fraction', F(3, 2**(a-1)) + F(d+2, 2**(d-1)) < F(1, 32))

    path = Path(__file__).resolve().parent / 'unweighted_finite_kernels.tsv'
    rows = dict(tuple(map(int, line.split()[:2])) for line in path.read_text().splitlines())
    small = []
    for n in range(a):
        crude = F(n**3, 8) + n.bit_length()
        upper = min(crude, F(rows[n], 4)) if n in rows else crude
        small.append(ceil(upper + 5*n + (2*n+F(21, 2))**2/4 + 31))
    checker.check('Small-order upper bound', max(small) <= 17981 and len(small) < 2**6)
    checker.check('Small-order gap at m=65', higman(65) - max(small) - 6 >= F(13237, 27))
    return checker.finish()


if __name__ == '__main__':
    raise SystemExit(main())
