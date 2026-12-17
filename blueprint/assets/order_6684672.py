"""Exact solvable count bound for 6684672."""

from math import gcd, log2

from cohomology_12288 import higman_lower
from cofactors_15_45 import group_bound
from screen_4194304 import kernels


ORDER = 51 * 2**17


def bound(*, sylow_exponent=17, kernel_bound=kernels):
    automorphisms = [
        tuple(unit * x % 51 for x in range(51))
        for unit in range(1, 51)
        if gcd(unit, 51) == 1
    ]
    assert len(automorphisms) == 32
    frobenius = tuple(2 * x % 51 for x in range(51))
    return group_bound(sylow_exponent, automorphisms, frobenius, ((3, 1), (17, 1)), kernel_bound)


if __name__ == '__main__':
    upper = bound()
    numerator, denominator = higman_lower(15, 8)
    assert upper < 2**437
    assert 2**238 * upper * denominator < numerator
    print(ORDER, upper, log2(upper), log2(numerator) - log2(denominator))
