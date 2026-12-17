"""Bound the rank-ten kernel contribution to order 3*2^23."""

from functools import cache
from math import comb, log2

from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from rank_six_65536 import profiles
from rank_ten_4194304 import exceptional_seed, frattini_order_1024
from rank_ten_4194304 import extension_exponent as ordinary_exponent
from s3_whole_layers import extension_exponent as whole_layers_exponent


D = 10
SEED = 20
TARGET = 23
SLACK_TWO_SEED = (SEED, 8, 4, 1)
EXCEPTIONAL_SEED = (SEED, 10, 3, 4)


@cache
def extension_exponent(n, rank, derived, group_class, first):
    args = n, rank, derived, group_class, first
    return min(ordinary_exponent(*args), whole_layers_exponent(*args))


def separated(n, derived, group_class):
    return group_class == 3 and n - D - derived <= 1


@cache
def lift_cost(n, derived, group_class, first):
    if n == TARGET:
        return 0
    tail = max((
        lift_cost(n + 1, derived + 1, next_class, next_first)
        for next_class, next_first in profiles(n + 1, D, derived + 1)
        if group_class <= next_class <= group_class + 1
        and first <= next_first <= first + (next_class == 2)
        and not separated(n + 1, derived + 1, next_class)
    ), default=-1)
    return extension_exponent(n, D, derived, group_class, first) + tail if tail >= 0 else -1


def descendants(seed_count, profile):
    exponent = lift_cost(*profile)
    return seed_count * 2**exponent if exponent >= 0 else 0


def slack_two_seed():
    total = 0
    for second in (1, 2):
        for third in range(1, 2 * second + 1):
            fourth = 8 - second - third
            if fourth <= 0:
                continue
            class_two = extension_exponent(D + 2 + second, D, second, 2, 1)
            class_three = extension_exponent(D + 2 + second + third, D, second + third, 3, 1)
            exponent = comb(D + 1, 2) + 3 + third + fourth
            exponent += third * class_two + fourth * class_three
            total += 2 * 2**exponent
    return total


@cache
def jacobi_first_layer(first):
    dimension = comb(D + 1, 2)
    count = gaussian(D, 2) * gaussian(dimension - 1, first - 1) * 2**D
    for rank in range(2, min(D, first) + 1):
        exponent = (D - rank) * comb(rank + 1, 2) + rank * comb(rank, 2) + rank * D
        count += gaussian(D, rank) * gaussian(dimension - rank, first - rank) * 2**exponent
    return min(gaussian(dimension, first), count)


def class_three_seed(n, derived, group_class, first):
    slack = n - D - derived
    next_dimension = extension_exponent(D + slack + first, D, first, 2, first)
    value = jacobi_first_layer(first) * gaussian(next_dimension, derived - first)
    if (n, derived, group_class, first) == EXCEPTIONAL_SEED:
        value = min(value, exceptional_seed())
    elif n == SEED:
        value = min(value, frattini_order_1024(D))
    return value


@cache
def branch_bounds():
    ordinary_cost = max(
        lift_cost(SEED, derived, group_class, first)
        for derived in range(SEED - D + 1)
        for group_class, first in profiles(SEED, D, derived)
        if not separated(SEED, derived, group_class)
        and (SEED, derived, group_class, first) != SLACK_TWO_SEED
    )
    ordinary = frattini_order_1024(D) * 2**ordinary_cost
    slack_two = descendants(slack_two_seed(), SLACK_TWO_SEED)
    class_three = sum(
        descendants(class_three_seed(n, derived, group_class, first), (n, derived, group_class, first))
        for n in range(SEED, TARGET + 1)
        for derived in (n - D - 1, n - D)
        for group_class, first in profiles(n, D, derived)
        if separated(n, derived, group_class)
    )
    abelian = sum(
        descendants(abelian_count(n, D), (n, 0, 1, 0))
        for n in range(SEED + 1, TARGET + 1)
    )
    return ordinary, slack_two, class_three, abelian


def bound():
    return sum(branch_bounds()) * (2**D + order_three_actions(D))


if __name__ == '__main__':
    total = bound()
    numerator, denominator = higman_lower(16, 9)
    if 8 * total * denominator >= numerator:
        raise AssertionError('The rank-ten subtotal exceeded one eighth of the comparison')
    print('Branch exponents before Sylow weight', [log2(value) for value in branch_bounds()])
    print('Weighted rank-ten exponent', log2(total))
