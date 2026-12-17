"""Use the exponent-24 rank bounds to compare prime odd parts at m=27."""

from fractions import Fraction
from functools import cache
from math import log2

from cofactor_three_m25 import sylow_weight
from cofactor_three_m26 import normal_sylow_bounds
from cohomology_12288 import higman_lower
from prime_odd_parts_m25 import subtotals
from prime_odd_parts_m26 import kernel_bound as previous


@cache
def kernel_bound(exponent, rank):
    if exponent != 24:
        return previous(exponent, rank)
    count, remainder = divmod(normal_sylow_bounds()[rank], sylow_weight(rank))
    if remainder:
        raise AssertionError('The kernel count must divide by the prescribed Sylow weight')
    return count


if __name__ == '__main__':
    m = 27
    lower = max(Fraction(*higman_lower(rank, m - rank)) for rank in range(1, m))
    counts = subtotals(m, kernel_bound, small_quotient_counts=True)
    print('Prime subtotal component exponents', [log2(count) for count in counts])
    print('Prime subtotal exponent', log2(sum(counts)))
    if 32 * sum(counts) >= lower:
        raise AssertionError('The prime odd-part count exceeded H/32')
