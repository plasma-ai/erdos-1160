"""Check the full cumulative group-count inequality at m=24."""

from math import log2

from cumulative_131072 import disjoint_family_limit
from order_12582912 import kernel_rank_bounds
from order_comparison_16777216 import upper_half_sum


def main():
    # The m=23 comparison bounds the earlier sum with order 4194304 excluded.
    earlier = 2**674 + sum(kernel_rank_bounds().values())
    excluded = earlier + upper_half_sum()
    numerator, denominator = disjoint_family_limit(15, 9)
    if excluded >= 2**777 or 2**777 * denominator >= numerator:
        raise AssertionError('The cumulative sum exceeded the disjoint-family comparison bound')
    print('Earlier-order subtotal exponent', log2(earlier))
    print('Sum bound with order 8388608 excluded', excluded, log2(excluded))
    print('Disjoint-family lower bound', (numerator + denominator - 1) // denominator)


if __name__ == '__main__':
    main()
