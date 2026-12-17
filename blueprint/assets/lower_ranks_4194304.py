"""Bound rank-seven, rank-eight and rank-nine kernels of order 2^22."""

from functools import cache
from math import log2
from unittest.mock import patch

import ranks_seven_eight_1048576 as recurrence
from cohomology_12288 import higman_lower, order_three_actions
from rank_nine_abelian_seed import abelian_bound, bound as rank_nine
from s3_rank_three import extension_exponent as pencil_exponent


original_exponent = recurrence.extension_exponent


def extension_exponent(*profile):
    return min(original_exponent(*profile), pencil_exponent(*profile))


@cache
def rank_seven_and_eight(n):
    caches = (recurrence.lift_cost, recurrence.ordinary_exponent,
              recurrence.rank_seven_seed, recurrence.rank_eight_seed)
    for function in caches:
        function.cache_clear()
    try:
        with patch.multiple(recurrence, extension_exponent=extension_exponent,
                            abelian_frattini=abelian_bound):
            return recurrence.bounds(n)
    finally:
        for function in caches:
            function.cache_clear()


def bounds(n=22):
    return {**rank_seven_and_eight(n), 9: rank_nine(n)}


if __name__ == '__main__':
    total = 0
    for rank, count in bounds().items():
        contribution = count * (2**rank + order_three_actions(rank))
        total += contribution
        print('Rank', rank, 'weighted exponent', log2(contribution))

    numerator, denominator = higman_lower(15, 9)
    if total >= 2**770 or 256 * total * denominator >= numerator:
        raise AssertionError('The weighted rank sum exceeded its comparison bound')
    print('Combined weighted exponent', log2(total))
