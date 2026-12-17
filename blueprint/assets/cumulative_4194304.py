"""Check the full cumulative group-count inequality at m=22."""

from math import log2

from cumulative_131072 import disjoint_family_limit
from order_3145728 import kernel_rank_bounds
from order_comparison_4194304 import upper_half_sum


def main():
    # The m=21 comparison bounds the earlier sum with order 1048576 excluded.
    earlier = 2**495 + sum(kernel_rank_bounds().values())
    excluded = earlier + upper_half_sum()
    numerator, denominator = disjoint_family_limit(14, 8)
    assert excluded < 2**579
    assert 2**583 * denominator < numerator
    assert excluded * denominator < numerator
    print('Earlier-order subtotal exponent', log2(earlier))
    print('Sum bound with order 2097152 excluded', excluded, log2(excluded))
    print('Disjoint-family lower bound', (numerator + denominator - 1) // denominator)


if __name__ == '__main__':
    main()
