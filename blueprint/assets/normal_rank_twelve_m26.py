"""Bound the rank-twelve normal Sylow contribution to order 3*2^24."""

from functools import cache
from itertools import combinations
from math import comb, log2

import class_three_rank_action_m26
import rank_four_class_four_m26
import rank_two_slack_two_m26
from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from normal_class_three_m26 import whole_layer_count
from normal_rank_eleven_m25 import improved_seed
from normal_rank_ten_m25 import extension_exponent
from rank_six_65536 import profiles


D = 12
SEED = 22
TARGET = 24


@cache
def lift_cost(n, derived, group_class, first):
    if n == TARGET:
        return 0
    tail = max((
        lift_cost(n + 1, derived + 1, next_class, next_first)
        for next_class, next_first in profiles(n + 1, D, derived + 1)
        if group_class <= next_class <= group_class + 1
        and first <= next_first <= first + (next_class == 2)
    ), default=-1)
    return extension_exponent(n, D, derived, group_class, first) + tail if tail >= 0 else -1


def descendants(seed_count, profile):
    exponent = lift_cost(*profile)
    return seed_count * 2**exponent if exponent >= 0 else 0


@cache
def rank_one_seed(group_class):
    total = 0
    first_layers = {1: 2 * 2**D * gaussian(D, 2), 2: 2**(comb(D + 1, 2) + 3)}
    for second, first_layer in first_layers.items():
        for cuts in combinations(range(second + 1, 8), group_class - 3):
            if cuts[0] - second > 2 * second:
                continue
            intervals = zip((second, *cuts), (*cuts, 8), strict=True)
            count = first_layer
            for quotient_class, (before, after) in enumerate(intervals, start=2):
                width = after - before
                cohomology = extension_exponent(D + 2 + before, D, before, quotient_class, 1)
                if second == 1:
                    count *= gaussian(cohomology, width)
                else:
                    count *= 2**((cohomology + 1) * width)
            total += count
    return total


@cache
def branch_bounds():
    separated = {
        (8, 3, 2): rank_two_slack_two_m26.bound(),
        (8, 4, 1): rank_one_seed(4),
        (8, 5, 1): rank_one_seed(5),
        (9, 3, 4): whole_layer_count(D, 1, 9, 3, 4),
        (10, 2, 10): gaussian(comb(D + 1, 2), 10),
        (10, 3, 4): class_three_rank_action_m26.bound(D, 10, 4),
        (10, 3, 5): class_three_rank_action_m26.bound(D, 10, 5),
        (10, 3, 6): class_three_rank_action_m26.bound(D, 10, 6),
        (10, 4, 4): rank_four_class_four_m26.bound(),
    }
    ordinary_cost = max(
        lift_cost(SEED, derived, group_class, first)
        for derived in range(SEED - D + 1)
        for group_class, first in profiles(SEED, D, derived)
        if (derived, group_class, first) not in separated
    )
    branch = {profile: descendants(value, (SEED, *profile)) for profile, value in separated.items()}
    branch['ordinary'] = improved_seed(D) * 2**ordinary_cost
    branch['abelian above seed'] = sum(
        descendants(abelian_count(n, D), (n, 0, 1, 0))
        for n in range(SEED + 1, TARGET + 1)
    )
    return branch


def bound():
    return sum(branch_bounds().values()) * (2**D + order_three_actions(D))


if __name__ == '__main__':
    weight = 2**D + order_three_actions(D)
    for profile, count in branch_bounds().items():
        print(profile, log2(weight * count))
    numerator, denominator = higman_lower(17, 9)
    upper = bound()
    if 256 * upper * denominator >= numerator:
        raise AssertionError('The rank-twelve contribution exceeded one two hundred fifty-sixth of the comparison')
    print('Weighted rank-twelve exponent', log2(upper))
    print('Share of Higman lower bound', upper * denominator / numerator)
