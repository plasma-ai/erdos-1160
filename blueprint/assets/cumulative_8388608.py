"""Check the full cumulative group-count inequality at m=23."""

from math import log2

from cumulative_131072 import disjoint_family_limit
from order_6291456 import kernel_rank_bounds
from order_comparison_8388608 import upper_half_sum


def main():
    # The m=22 comparison bounds the earlier sum with order 2097152 excluded.
    earlier = 2**579 + sum(kernel_rank_bounds().values())
    excluded = earlier + upper_half_sum()
    numerator, denominator = disjoint_family_limit(15, 8)
    assert excluded < 2**674
    assert 2**674 * denominator < numerator
    assert excluded * denominator < numerator
    print('Earlier-order subtotal exponent', log2(earlier))
    print('Sum bound with order 4194304 excluded', excluded, log2(excluded))
    print('Disjoint-family lower bound', (numerator + denominator - 1) // denominator)


if __name__ == '__main__':
    main()
