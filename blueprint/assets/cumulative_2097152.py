"""Check the full cumulative group-count inequality at m=21."""

from math import log2

from cumulative_1048576 import excluded_sum
from cumulative_131072 import disjoint_family_limit
from order_1572864 import kernel_rank_bounds
from order_comparison_2097152 import upper_half_sum


def main():
    earlier = excluded_sum() + sum(kernel_rank_bounds().values())
    excluded = earlier + upper_half_sum()
    numerator, denominator = disjoint_family_limit(13, 8)
    assert excluded < 2**495
    assert 2**498 * denominator < numerator
    assert excluded * denominator < numerator
    print('Earlier-order subtotal exponent', log2(earlier))
    print('Sum bound with order 1048576 excluded', excluded, log2(excluded))
    print('Disjoint-family lower bound', (numerator + denominator - 1) // denominator)


if __name__ == '__main__':
    main()
