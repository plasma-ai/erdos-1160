"""Bound the rank-nine kernel contribution to order 3*2^24."""

from functools import cache
from math import comb, log2, prod
from unittest.mock import patch

import rank_nine_2097152 as recurrence
from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from normal_elementary_lifts_m26 import elementary_lifts
from normal_rank_ten_m25 import extension_exponent
from rank_nine_abelian_seed import refined_branches
from rank_seven_65536 import basis_bound
from rank_six_65536 import profiles
from rank_ten_4194304 import abelian_seeds


RANK = 9
SEED = 19
TARGET = 24
CLASS_FOUR = (10, 4, 4)
CYCLIC_FIRST = (8, 4, 1)
CLASS_THREE = (10, 3, 4)


def cyclic_first_seed(rank):
    """Count profile (d+10,8,4,1) by its lower central layers."""
    total = 0
    for second in (1, 2):
        for third in range(1, 2 * second + 1):
            fourth = 8 - second - third
            class_two = extension_exponent(rank + 2 + second, rank, second, 2, 1)
            class_three = extension_exponent(rank + 2 + second + third, rank, second + third, 3, 1)
            exponent = comb(rank + 1, 2) + 3 + third + fourth
            exponent += third * class_two + fourth * class_three
            total += 2 * 2**exponent
    return total


def class_three_seed(rank):
    """Count profile (d+10,10,3,4) using its Frattini action."""
    involutions = 1
    total = sum(count for partition, count in abelian_seeds(rank).items() if max(partition) == 2)
    for deviation in range(1, 5):
        involutions += gaussian(6, deviation) * prod(2**4 - 2**i for i in range(deviation))
        actions = sum(basis_bound(involutions, r) for r in range(1, rank + 1))
        exponent = comb(rank, 2) * (10 - deviation) + rank * (10 - 2 * deviation)
        total += actions * 2**exponent
    return total


@cache
def branch_bounds():
    for function in (recurrence.class_three_count, recurrence.lift_cost):
        function.cache_clear()
    try:
        with patch.multiple(recurrence, branch_bounds=refined_branches,
                            extension_exponent=lambda n, k, c, f: extension_exponent(n, RANK, k, c, f)):
            def descendants(count, n, k, c, f):
                cost = recurrence.lift_cost(n, k, c, f, TARGET)
                return count * 2**cost if cost >= 0 else 0

            ordinary_cost = max(
                recurrence.lift_cost(SEED, k, c, f, TARGET)
                for k in range(11) for c, f in profiles(SEED, RANK, k)
                if not recurrence.separated(SEED, k, c)
                and (k, c, f) not in (CLASS_FOUR, CYCLIC_FIRST)
            )
            seed_count = sum(refined_branches().values())
            return {
                'ordinary seeds': seed_count * 2**ordinary_cost,
                'elementary abelianization class four seed': seed_count * elementary_lifts(
                    SEED, RANK, *CLASS_FOUR, TARGET
                ),
                'cyclic first layer class four seed': descendants(cyclic_first_seed(RANK), SEED, *CYCLIC_FIRST),
                'class three with elementary abelianization seed': descendants(class_three_seed(RANK), SEED, *CLASS_THREE),
                'other separated profiles': sum(
                    descendants(recurrence.class_three_count(n, k, f), n, k, c, f)
                    for n in range(SEED, TARGET)
                    for k in (n - RANK - 1, n - RANK)
                    for c, f in profiles(n, RANK, k)
                    if c == 3 and (n != SEED or (k, c, f) != CLASS_THREE)
                ),
                'abelian terminal seeds': sum(
                    descendants(abelian_count(n, RANK), n, 0, 1, 0)
                    for n in range(SEED + 1, TARGET + 1)
                ),
            }
    finally:
        for function in (recurrence.class_three_count, recurrence.lift_cost):
            function.cache_clear()


def bound():
    return sum(branch_bounds().values()) * (2**RANK + order_three_actions(RANK))


if __name__ == '__main__':
    total = bound()
    numerator, denominator = higman_lower(17, 9)
    if 256 * total * denominator >= numerator:
        raise AssertionError('The rank-nine subtotal exceeded one two hundred fifty-sixth of Higman')
    weight = 2**RANK + order_three_actions(RANK)
    for label, count in branch_bounds().items():
        print(label, log2(count * weight))
    print('Weighted rank-nine exponent', log2(total))
    print('Fraction of Higman lower bound', total * denominator / numerator)
