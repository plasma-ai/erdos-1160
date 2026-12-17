"""Use the exponent-23 kernel bounds in the prime odd-part comparison."""

from fractions import Fraction
from functools import cache
from math import log2

from cofactor_three_m25 import normal_sylow_bounds, sylow_weight
from cohomology_12288 import higman_lower
from prime_odd_parts_m25 import subtotals
from screen_16777216 import kernels


@cache
def kernel_bound(exponent, rank):
    if exponent == 23:
        count, remainder = divmod(normal_sylow_bounds()[rank], sylow_weight(rank))
        if remainder:
            raise AssertionError('The weighted kernel bound must be divisible by its Sylow weight')
        return count
    return kernels(exponent, rank)


def main():
    m = 26
    lower = max(Fraction(*higman_lower(d, m - d)) for d in range(1, m))
    counts = subtotals(m, kernel_bound, small_quotient_counts=True)
    upper = sum(counts)
    print('Component exponents', [log2(count) for count in counts])
    print('Prime odd-part bound exponent', log2(upper))
    if 32 * upper >= lower:
        raise AssertionError('Prime odd-part bound exceeded the comparison allowance')


if __name__ == '__main__':
    main()
