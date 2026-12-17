"""Bound rank-nine groups of order 2^21 by separating class-three quotients."""

from functools import cache
from math import comb, log2


from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from rank_nine_524288 import branch_bounds
from rank_six_65536 import profiles
from ranks_seven_eight_1048576 import extension_exponent as two_pencil_exponent
from s3_rank_three import extension_exponent as three_pencil_exponent


RANK = 9
SEED = 19


def separated(n, k, group_class):
    return group_class == 3 and n - RANK - k <= 1


@cache
def extension_exponent(n, k, group_class, first):
    args = n, RANK, k, group_class, first
    return min(two_pencil_exponent(*args), three_pencil_exponent(*args))


@cache
def lift_cost(n, k, group_class, first, target):
    if n == target:
        return 0
    tail = max((
        lift_cost(n + 1, k + 1, next_class, next_first, target)
        for next_class, next_first in profiles(n + 1, RANK, k + 1)
        if group_class <= next_class <= group_class + 1
        and first <= next_first <= first + (next_class == 2)
        and (n + 1 == target or not separated(n + 1, k + 1, next_class))
    ), default=-1)
    if tail < 0:
        return -1
    return extension_exponent(n, k, group_class, first) + tail


@cache
def class_three_count(n, k, first):
    slack = n - RANK - k
    first_dimension = comb(RANK + 1, 2)
    next_dimension = extension_exponent(RANK + slack + first, first, 2, first)
    value = gaussian(first_dimension, first) * gaussian(next_dimension, k - first)
    if n == SEED:
        value = min(value, branch_bounds()['Abelian Frattini subgroup'])
    return value


@cache
def ordinary_exponent(target):
    return max(
        lift_cost(SEED, k, group_class, first, target)
        for k in range(SEED - RANK + 1) for group_class, first in profiles(SEED, RANK, k)
        if not separated(SEED, k, group_class)
    )


@cache
def branch_counts(target):
    ordinary = sum(branch_bounds().values()) * 2**ordinary_exponent(target)
    class_three = sum(
        class_three_count(n, k, first) * 2**exponent
        for n in range(SEED, target) for k in (n - RANK - 1, n - RANK)
        for group_class, first in profiles(n, RANK, k) if group_class == 3
        for exponent in (lift_cost(n, k, group_class, first, target),) if exponent >= 0
    )
    abelian = sum(
        abelian_count(n, RANK) * 2**exponent
        for n in range(SEED + 1, target + 1)
        for exponent in (lift_cost(n, 0, 1, 0, target),) if exponent >= 0
    )
    return ordinary, class_three, abelian


def bound(target=21):
    return sum(branch_counts(target))


if __name__ == '__main__':
    assert ordinary_exponent(21) == 192
    weight = 2**RANK + order_three_actions(RANK)
    total = bound() * weight
    numerator, denominator = higman_lower(15, 8)
    assert total < 2**671
    assert 8 * total * denominator < numerator
    print('Weighted rank-nine contribution', total, log2(total))
