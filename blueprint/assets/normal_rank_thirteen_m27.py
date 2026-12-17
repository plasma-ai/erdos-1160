"""Bound the rank-twelve and rank-thirteen normal Sylow contributions."""

from functools import cache
from math import log2

import class_four_rank_action_m27
import larger_excess_seed_m27
import normal_rank_actions_m27
from cohomology_12288 import abelian_count, higman_lower, order_three_actions
from normal_class_three_m26 import whole_layer_count
from normal_elementary_lifts_m26 import elementary_lifts
from normal_middle_ranks_m26 import lift_exponent
from normal_rank_thirteen_m26 import refined_seed
from rank_six_65536 import profiles


RANK = 13
TARGET = 25
LARGER_EXCESS = (
    (6, 3, 1),
    (7, 3, 2),
    (7, 4, 1),
    (8, 3, 2),
    (8, 3, 3),
    (8, 4, 1),
    (8, 4, 2),
    (8, 5, 1),
)


@cache
def central_lift_cost(rank, n, derived, group_class, first):
    if n == TARGET:
        return 0
    following = (
        central_lift_cost(rank, n + 1, derived + 1, next_class, next_first)
        for next_class, next_first in profiles(n + 1, rank, derived + 1)
        if group_class <= next_class <= group_class + 1
        and first <= next_first <= first + (next_class == 2)
    )
    tail = max(following, default=-1)
    if tail < 0:
        return -1
    return lift_exponent(n, rank, derived, group_class, first) + tail


def central_lifts(rank, n, derived, group_class, first):
    cost = central_lift_cost(rank, n, derived, group_class, first)
    return 2**cost if cost >= 0 else 0


def layer_lifts(rank, n, derived, group_class, first, allow_same=True):
    return elementary_lifts(n, rank, derived, group_class, first, TARGET, allow_same)


def class_three_profiles(rank, seed_order, seed_count):
    for n in range(seed_order, TARGET + 1):
        for excess in (0, 1):
            derived = n - rank - excess
            for group_class, first in profiles(n, rank, derived):
                if group_class != 3:
                    continue
                count = whole_layer_count(rank, excess, derived, group_class, first)
                if excess == 0 and derived - first >= 3:
                    count = min(count, normal_rank_actions_m27.class_three_seed(rank, derived, first))
                if n == seed_order:
                    count = min(count, seed_count)
                yield (n, derived, group_class, first), count * layer_lifts(
                    rank, n, derived, group_class, first, allow_same=False
                )


@cache
def branch_bounds(rank=RANK):
    seed_order = rank + 10
    seed_count = refined_seed(rank)
    branches = dict(class_three_profiles(rank, seed_order, seed_count))
    ordinary = 0
    for derived in range(11):
        excess = 10 - derived
        for group_class, first in profiles(seed_order, rank, derived):
            profile = (derived, group_class, first)
            key = (seed_order, *profile)
            if excess <= 1:
                if group_class == 3:
                    continue
                multiplier = layer_lifts(rank, *key)
            else:
                multiplier = central_lifts(rank, *key)
            if profile in LARGER_EXCESS:
                branches[key] = multiplier * larger_excess_seed_m27.bound(rank, excess, *profile)
            elif derived == 10 and group_class == 4 and first in (4, 5):
                count = min(class_four_rank_action_m27.bound(rank, first),
                            normal_rank_actions_m27.class_four_seed(rank, first))
                branches[key] = multiplier * count
            elif derived == 10 and group_class == 5 and first == 4:
                branches[key] = multiplier * class_four_rank_action_m27.class_five_bound(rank)
            else:
                ordinary = max(ordinary, multiplier)
    branches['ordinary'] = seed_count * ordinary
    branches['abelian above seed'] = sum(
        abelian_count(n, rank) * central_lifts(rank, n, 0, 1, 0)
        for n in range(seed_order + 1, TARGET + 1)
    )
    return branches


def bound(rank=RANK):
    return sum(branch_bounds(rank).values()) * (2**rank + order_three_actions(rank))


if __name__ == '__main__':
    numerator, denominator = higman_lower(17, 10)
    upper = sum(bound(rank) for rank in (12, RANK))
    if 64 * upper * denominator >= numerator:
        raise AssertionError('Ranks twelve and thirteen exceeded their combined comparison allowance')
    for rank in (12, RANK):
        weight = 2**rank + order_three_actions(rank)
        largest = sorted(
            (log2(weight * count), str(profile)) for profile, count in branch_bounds(rank).items() if count
        )[-10:]
        print('Rank and weighted exponent', rank, log2(bound(rank)))
        print('Largest weighted branches', largest[::-1])
    print('Share of Higman lower bound', upper * denominator / numerator)
