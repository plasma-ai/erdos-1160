"""Bound normal-Sylow ranks fourteen and fifteen at order 3*2^27."""

from functools import cache
from math import comb, log2

import class_four_excess_two_m29
import class_four_rank_action_m27
import class_four_seed_m28
import larger_excess_seed_m27
import narrow_third_layer_m29
import normal_rank_actions_m27
import normalized_class_three_m29
import rank_two_pivot_seed_m28
from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from normal_class_three_m26 import whole_layer_count
from grouped_larger_excess_m29 import grouped_lifts
from normal_ranks_fourteen_fifteen_m28 import seed_pool, seed_pools, thin_class_three_seed
from order_12582912 import shear_orbit_count
from rank_four_pencil_m28 import extension_exponent
from rank_six_65536 import profiles


TARGET = 27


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
    return extension_exponent(n, rank, derived, group_class, first) + tail if tail >= 0 else -1


def central_lifts(rank, n, derived, group_class, first):
    cost = central_lift_cost(rank, n, derived, group_class, first)
    return 2**cost if cost >= 0 else 0


@cache
def layer_lifts(rank, n, derived, group_class, first, allow_same=True):
    if n == TARGET:
        return 1
    dimension = extension_exponent(n, rank, derived, group_class, first)
    total = 0
    minimum_class = max(2, group_class + (not allow_same))
    for next_class in range(minimum_class, group_class + 2):
        if next_class == 3:
            continue
        for width in range(1, TARGET - n + 1):
            next_derived = derived + width
            next_first = next_derived if next_class == 2 else first
            if (next_class, next_first) not in profiles(n + width, rank, next_derived):
                continue
            total += gaussian(dimension, width) * layer_lifts(
                rank, n + width, next_derived, next_class, next_first, False
            )
    return total


@cache
def revised_seed_pools(rank):
    pools = seed_pools(rank).copy()
    relations = comb(rank + 1, 2)
    central_cyclic_four = gaussian(relations - 1, 8) * 2**relations
    pools['class at most two'] += central_cyclic_four - 2**(9 * relations)
    return pools


def class_three_branches(rank, seed_order):
    for n in range(seed_order, TARGET + 1):
        for excess in (0, 1):
            derived = n - rank - excess
            for group_class, first in profiles(n, rank, derived):
                if group_class != 3:
                    continue
                count = whole_layer_count(rank, excess, derived, group_class, first)
                if excess == 0 and (derived, first) == (10, 4):
                    count = min(count, rank_two_pivot_seed_m28.bound(rank))
                elif excess == 0 and (derived, first) == (10, 5):
                    count = min(count, normalized_class_three_m29.bound(rank))
                elif excess == 0 and derived - first >= 3:
                    count = min(count, normal_rank_actions_m27.class_three_seed(rank, derived, first))
                elif excess == 0:
                    count = min(count, thin_class_three_seed(rank, derived, first),
                                narrow_third_layer_m29.bound(rank, derived, first))
                if n == seed_order:
                    pool = seed_pool(derived, group_class, first, excess)
                    count = min(count, revised_seed_pools(rank)[pool])
                lifts = layer_lifts(rank, n, derived, group_class, first, False)
                yield (n, derived, group_class, first), count * lifts


def direct_seed(rank, excess, derived, group_class, first):
    if group_class == 2:
        if excess == 0:
            return shear_orbit_count(rank, 10)
        if excess == 1:
            return whole_layer_count(rank, excess, derived, group_class, first)
    if excess >= 2 and group_class >= 3:
        if (derived, group_class, first) == (8, 4, 2):
            return class_four_excess_two_m29.bound(rank)
        return larger_excess_seed_m27.bound(rank, excess, derived, group_class, first)
    if excess == 0 and group_class == 4:
        return class_four_seed_m28.bound(rank, first)
    if excess == 0 and group_class >= 5:
        return class_four_rank_action_m27.class_five_bound(rank)
    if excess <= 1 and group_class >= 2:
        return whole_layer_count(rank, excess, derived, group_class, first)
    return None


@cache
def branch_bounds(rank):
    seed_order = rank + 10
    pools = revised_seed_pools(rank)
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
                lifts = layer_lifts(rank, seed_order, *profile)
            else:
                lifts = min(central_lifts(rank, seed_order, *profile),
                            grouped_lifts(rank, seed_order, *profile, TARGET))
            count = direct_seed(rank, excess, *profile)
            if count is not None and count < pools[pool]:
                terms[key] = count * lifts
            else:
                maxima[pool] = max(maxima[pool], lifts)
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
    numerator, denominator = higman_lower(19, 10)
    total = sum(bound(rank) for rank in (14, 15))
    for rank in (14, 15):
        weight = 2**rank + order_three_actions(rank)
        print(rank, log2(bound(rank)))
        print(sorted((log2(count * weight), str(key)) for key, count in branch_bounds(rank).items()
                     if count)[-8:][::-1])
    print('Combined rank-fourteen and rank-fifteen exponent', log2(total))
    if 256 * total * denominator >= numerator:
        raise AssertionError('Ranks fourteen and fifteen exceeded their comparison allowance')
