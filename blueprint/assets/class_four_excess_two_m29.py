"""Count class-four seeds with excess two and first commutator rank two."""

from functools import cache
from math import comb, log2

from cohomology_12288 import gaussian, higman_lower, order_three_actions
from larger_excess_seed_m27 import coefficient_types
from normal_class_three_m26 import jacobi_first_layer
from normal_rank_ten_m25 import extension_exponent


@cache
def bound(rank):
    relations = comb(rank + 1, 2)
    total = 0

    class_two = extension_exponent(rank + 4, rank, 2, 2, 2)
    initial = 2 * jacobi_first_layer(rank, 2)
    for third in range(1, 6):
        derived = 2 + third
        fourth = 8 - derived
        class_three = min(
            extension_exponent(rank + 2 + derived, rank, derived, 3, 2),
            relations + 4 * derived - 4,
        )
        total += initial * gaussian(class_two, third) * gaussian(class_three, fourth)

    class_two = extension_exponent(rank + 5, rank, 3, 2, 2)
    for third in range(1, 5):
        derived = 3 + third
        fourth = 8 - derived
        class_three = extension_exponent(rank + 2 + derived, rank, derived, 3, 2)
        exponent = 2 * relations + 3 + third * class_two + fourth * class_three
        total += coefficient_types(third, 2) * coefficient_types(fourth, 2) * 2**exponent
    return total


if __name__ == '__main__':
    from unittest.mock import patch

    import normal_rank_thirteen_m28 as recurrence

    numerator, denominator = higman_lower(19, 10)
    with patch.object(recurrence, 'TARGET', 27):
        for rank in (12, 13):
            seed = bound(rank)
            lifted = seed * recurrence.central_lifts(rank, rank + 10, 8, 4, 2)
            weighted = lifted * (2**rank + order_three_actions(rank))
            if 2**18 * weighted * denominator >= numerator:
                raise AssertionError('The larger-excess branch exceeded its comparison allowance')
            print('Rank', rank, 'seed exponent', log2(seed), 'weighted exponent', log2(weighted))
