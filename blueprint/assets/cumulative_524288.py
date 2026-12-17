"""Check the full cumulative group-count inequality at m=19."""

from cumulative_131072 import disjoint_family_limit
from order_393216 import kernel_rank_bounds
from order_comparison_524288 import upper_bounds


# The exact sum bound for the m=18 comparison, excluding order 131072.
PREVIOUS_EXCLUDED = 92100264361481478130134012921820043359251524386267979352877477078536047058789050488630446


def main():
    new, _ = upper_bounds()
    excluded = PREVIOUS_EXCLUDED + sum(kernel_rank_bounds().values()) + sum(new.values())
    numerator, denominator = disjoint_family_limit(12, 7)
    assert excluded * denominator < numerator
    print('Sum bound with order 262144 excluded', excluded)
    print('Disjoint-family lower bound', (numerator + denominator - 1) // denominator)


if __name__ == '__main__':
    main()
