"""Check the full cumulative group-count inequality at m=20."""

from cumulative_131072 import disjoint_family_limit
from order_786432 import kernel_rank_bounds
from order_comparison_1048576 import upper_bounds


# The exact sum bound for the m=19 comparison, excluding order 262144.
PREVIOUS_EXCLUDED = 77814620054123626115711395166545546518255366969858002846567170481270379921987704945530735357257217427233571


def excluded_sum():
    new, _ = upper_bounds()
    return PREVIOUS_EXCLUDED + sum(kernel_rank_bounds().values()) + sum(new.values())


def main():
    excluded = excluded_sum()
    numerator, denominator = disjoint_family_limit(13, 7)
    assert excluded * denominator < numerator
    print('Sum bound with order 524288 excluded', excluded)
    print('Disjoint-family lower bound', (numerator + denominator - 1) // denominator)


if __name__ == '__main__':
    main()
