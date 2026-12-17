"""Bound normal-Sylow ranks fourteen and fifteen at order 3*2^26."""

from functools import cache
from math import comb, log2, prod

import class_four_rank_action_m27
import larger_excess_seed_m27
import normal_rank_actions_m27
from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from normal_class_three_m26 import whole_layer_count
from normal_elementary_lifts_m26 import elementary_lifts
from normal_middle_ranks_m26 import lift_exponent
from normal_rank_thirteen_m26 import refined_seed
from normal_rank_thirteen_m27 import LARGER_EXCESS
from order_12582912 import shear_orbit_count
from rank_seven_65536 import basis_bound
from rank_six_65536 import profiles


TARGET = 26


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
    return lift_exponent(n, rank, derived, group_class, first) + tail if tail >= 0 else -1


def central_lifts(rank, n, derived, group_class, first):
    cost = central_lift_cost(rank, n, derived, group_class, first)
    return 2**cost if cost >= 0 else 0


@cache
def seed_pools(rank):
    relations = comb(rank + 1, 2)
    exterior = comb(rank, 2)
    noncentral = refined_seed(rank) - gaussian(relations, 10)
    class_two = noncentral + shear_orbit_count(rank, 10)
    class_three = noncentral - 2**(9 * relations)
    class_three_without_inversion = class_three - 2**(9 * relations)
    higher_class = class_three_without_inversion - 36 * 2**(9 * exterior + 8 * rank)
    return {
        'class at most two': class_two,
        'class three': class_three,
        'class three without inversion': class_three_without_inversion,
        'class at least four': higher_class,
    }


def seed_pool(derived, group_class, first, excess):
    if group_class <= 2:
        return 'class at most two'
    if group_class >= 4:
        return 'class at least four'
    if derived - first >= 3 or (derived - first == 2 and excess <= 1):
        return 'class three without inversion'
    return 'class three'


@cache
def thin_class_three_seed(rank, derived, first):
    """Count class-three seeds with elementary abelianization and third rank one or two."""
    width = derived - first
    exterior = comb(rank, 2)
    total = 0
    maps = 1
    for action_rank in range(1, min(first, width) + 1):
        maps += gaussian(width, action_rank) * prod(2**first - 2**j for j in range(action_rank))
        actions = sum(basis_bound(maps, size) for size in range(1, rank + 1))
        total += sum(
            actions * 2**((derived - action_rank) * exterior
                          + rank * (derived - action_rank - abs(squares - action_rank)))
            for squares in range(min(first, width) + 1)
        )
    return total


def class_three_branches(rank, seed_order):
    for n in range(seed_order, TARGET + 1):
        for excess in (0, 1):
            derived = n - rank - excess
            for group_class, first in profiles(n, rank, derived):
                if group_class != 3:
                    continue
                count = whole_layer_count(rank, excess, derived, group_class, first)
                if excess == 0 and derived - first >= 3:
                    count = min(count, normal_rank_actions_m27.class_three_seed(rank, derived, first))
                elif excess == 0:
                    count = min(count, thin_class_three_seed(rank, derived, first))
                if n == seed_order:
                    pool = seed_pool(derived, group_class, first, excess)
                    count = min(count, seed_pools(rank)[pool])
                lifts = elementary_lifts(n, rank, derived, group_class, first, TARGET, False)
                yield (n, derived, group_class, first), count * lifts


@cache
def branch_bounds(rank):
    seed_order = rank + 10
    pools = seed_pools(rank)
    terms = dict(class_three_branches(rank, seed_order))
    maxima = dict.fromkeys(pools, 0)
    for derived in range(11):
        excess = 10 - derived
        for group_class, first in profiles(seed_order, rank, derived):
            profile = derived, group_class, first
            key = seed_order, *profile
            if key in terms:
                continue
            pool = seed_pool(*profile, excess)
            if excess <= 1:
                lifts = elementary_lifts(seed_order, rank, *profile, TARGET)
            else:
                lifts = central_lifts(rank, seed_order, *profile)
            if profile in LARGER_EXCESS:
                count = larger_excess_seed_m27.bound(rank, excess, *profile)
            elif derived == 10 and group_class == 4 and first in (4, 5):
                count = min(class_four_rank_action_m27.bound(rank, first),
                            normal_rank_actions_m27.class_four_seed(rank, first))
            elif profile == (10, 5, 4):
                count = class_four_rank_action_m27.class_five_bound(rank)
            else:
                maxima[pool] = max(maxima[pool], lifts)
                continue
            terms[key] = min(count, pools[pool]) * lifts
    for pool, count in pools.items():
        terms[pool] = count * maxima[pool]
    terms['abelian above seed'] = sum(
        abelian_count(n, rank) * central_lifts(rank, n, 0, 1, 0)
        for n in range(seed_order + 1, TARGET + 1)
    )
    return terms


def bound(rank):
    return sum(branch_bounds(rank).values()) * (2**rank + order_three_actions(rank))


if __name__ == '__main__':
    numerator, denominator = higman_lower(18, 10)
    total = sum(bound(rank) for rank in (14, 15))
    if 2**10 * total * denominator >= numerator:
        raise AssertionError('Ranks fourteen and fifteen exceeded their comparison allowance')
    for rank in (14, 15):
        weight = 2**rank + order_three_actions(rank)
        print(rank, log2(bound(rank)))
        print(sorted((log2(count * weight), str(key)) for key, count in branch_bounds(rank).items()
                     if count)[-8:][::-1])
    print('Combined rank-fourteen and rank-fifteen exponent', log2(total))
