"""Bound normal-Sylow ranks with Frattini order at least 2^12."""

from functools import cache
from math import log2
from unittest.mock import patch

import class_four_excess_two_m29
import class_four_action_orbits_m30
import class_four_rank_action_m27
import class_four_seed_m28
import class_three_action_orbits_m30
import class_two_profiles_m30
import larger_excess_profiles_m30
import larger_excess_seed_m27
import narrow_third_layer_m29
import normal_rank_actions_m27
import normalized_class_three_m29
import rank_two_pivot_seed_m28
import slack_one_class_three_m30
from cohomology_12288 import abelian_count, gaussian, order_three_actions
from normal_class_three_m26 import whole_layer_count
from grouped_larger_excess_m29 import kernel_classes
from higher_tensor_m30 import extension_exponent
from normal_ranks_fourteen_fifteen_m28 import seed_pool, seed_pools, thin_class_three_seed
from normal_high_ranks_m30 import largest_higman
from rank_six_65536 import profiles



@cache
def central_lift_cost(rank, n, derived, group_class, first, target, elementary=False):
    if n == target:
        return 0
    following = (
        central_lift_cost(rank, n + 1, derived + 1, next_class, next_first, target, elementary)
        for next_class, next_first in profiles(n + 1, rank, derived + 1)
        if group_class <= next_class <= group_class + 1
        and first <= next_first <= first + (next_class == 2)
    )
    tail = max(following, default=-1)
    return extension_exponent(n, rank, derived, group_class, first, elementary) + tail if tail >= 0 else -1


def central_lifts(rank, n, derived, group_class, first, target, elementary=False):
    cost = central_lift_cost(rank, n, derived, group_class, first, target, elementary)
    return 2**cost if cost >= 0 else 0


@cache
def layer_lifts(rank, n, derived, group_class, first, target, allow_same=True):
    if n == target:
        return 1
    dimension = extension_exponent(n, rank, derived, group_class, first)
    total = 0
    minimum_class = max(2, group_class + (not allow_same))
    for next_class in range(minimum_class, group_class + 2):
        if next_class == 3:
            continue
        for width in range(1, target - n + 1):
            next_derived = derived + width
            next_first = next_derived if next_class == 2 else first
            if (next_class, next_first) not in profiles(n + width, rank, next_derived):
                continue
            total += gaussian(dimension, width) * layer_lifts(
                rank, n + width, next_derived, next_class, next_first, target, False
            )
    return total


@cache
def grouped_lifts(rank, n, derived, group_class, first, target, allow_same=True, elementary=False):
    if n == target:
        return 1
    largest_exponent = 1 if elementary else 1 + (n - rank - derived) // 2
    dimension = extension_exponent(n, rank, derived, group_class, first, elementary)
    minimum_class = max(2, group_class + (not allow_same))
    total = 0
    for width in range(1, target - n + 1):
        next_n, next_derived = n + width, derived + width
        maximum = max((
            grouped_lifts(rank, next_n, next_derived, next_class, next_first, target, False, elementary)
            for next_class, next_first in profiles(next_n, rank, next_derived)
            if minimum_class <= next_class <= group_class + 1
            and first <= next_first <= first + width * (next_class == 2)
        ), default=0)
        total += kernel_classes(dimension, width, largest_exponent) * maximum
    return total


def class_three_branches(rank, seed_order, target):
    for n in range(seed_order, target + 1):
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
                if excess == 0:
                    count = min(count, class_three_action_orbits_m30.bound(rank, derived, first))
                elif derived - first >= 3:
                    count = min(count, slack_one_class_three_m30.bound(rank, derived, first))
                if n == seed_order:
                    pool = seed_pool(derived, group_class, first, excess)
                    count = min(count, seed_pools(rank)[pool])
                lifts = layer_lifts(rank, n, derived, group_class, first, target, False)
                yield (n, derived, group_class, first), count * lifts


def direct_seed(rank, excess, derived, group_class, first):
    if excess >= 2 and group_class >= 3:
        if (derived, group_class, first) == (8, 4, 2):
            with patch.object(class_four_excess_two_m29, 'extension_exponent', extension_exponent):
                return class_four_excess_two_m29.bound.__wrapped__(rank)
        with patch.object(larger_excess_seed_m27, 'extension_exponent', extension_exponent):
            return larger_excess_seed_m27.bound.__wrapped__(rank, excess, derived, group_class, first)
    if excess == 0 and group_class == 4:
        return min(class_four_seed_m28.bound(rank, first), class_four_action_orbits_m30.bound(rank, first))
    if excess == 0 and group_class >= 5:
        return min(class_four_rank_action_m27.class_five_bound(rank),
                   class_four_action_orbits_m30.higher_class_bound(rank))
    if excess <= 1 and group_class >= 2:
        return whole_layer_count(rank, excess, derived, group_class, first)
    return None


@cache
def branch_bounds(rank, target):
    seed_order = rank + 10
    pools = seed_pools(rank)
    terms = dict(class_three_branches(rank, seed_order, target))
    maxima = dict.fromkeys(pools, 0)
    for derived in range(11):
        excess = 10 - derived
        for group_class, first in profiles(seed_order, rank, derived):
            profile = derived, group_class, first
            key = seed_order, *profile
            if group_class <= 2 or key in terms:
                continue
            pool = seed_pool(*profile, excess)
            if excess <= 1:
                lifts = layer_lifts(rank, seed_order, *profile, target)
            else:
                lifts = min(central_lifts(rank, seed_order, *profile, target),
                            grouped_lifts(rank, seed_order, *profile, target))
            count = direct_seed(rank, excess, *profile)
            if excess == 2 and first == 2:
                split_counts = larger_excess_profiles_m30.bounds(rank, excess, *profile)
                elementary_lifts = min(
                    central_lifts(rank, seed_order, *profile, target, True),
                    grouped_lifts(rank, seed_order, *profile, target, elementary=True),
                )
                direct = min(count * lifts, split_counts[False] * lifts + split_counts[True] * elementary_lifts)
                if direct < pools[pool] * lifts:
                    terms[key] = direct
                else:
                    maxima[pool] = max(maxima[pool], lifts)
                continue
            if count is not None and count < pools[pool]:
                terms[key] = count * lifts
            else:
                maxima[pool] = max(maxima[pool], lifts)
    for pool, count in pools.items():
        terms[pool] = count * maxima[pool]
    terms.update(class_two_branches(rank, seed_order, target))
    terms['abelian targets'] = abelian_count(target, rank)
    return terms


def class_two_branches(rank, seed_order, target):
    for n in range(seed_order, target + 1):
        for derived in range(1, n - rank + 1):
            excess = n - rank - derived
            if excess <= 1 and n != target:
                continue
            for group_class, first in profiles(n, rank, derived):
                if group_class != 2:
                    continue
                lifts = grouped_lifts(rank, n, derived, group_class, first, target, False)
                if lifts:
                    count = class_two_profiles_m30.bound(rank, excess, derived, first)
                    yield (n, derived, group_class, first), count * lifts


def bound(rank, target):
    return sum(branch_bounds(rank, target).values()) * (2**rank + order_three_actions(rank))


def bounds(m):
    return {rank: bound(rank, m - 2) for rank in range(14, m - 13)}


if __name__ == '__main__':
    from normal_high_ranks_m30 import bounds as small_frattini_bounds

    for m, multiplier in ((30, 2**15), (31, 2**14), (32, 2**14), (33, 2**14)):
        lower, _ = largest_higman(m)
        terms = {**bounds(m), **small_frattini_bounds(m)}
        if set(terms) != set(range(14, m - 1)):
            raise AssertionError('Ranks fourteen and above are not covered exactly')
        total = sum(terms.values())
        if multiplier * total * lower.denominator >= lower.numerator:
            raise AssertionError(f'The normal Sylow subtotal exceeded its allowance at m={m}')
        print(m, log2(total), total * lower.denominator / lower.numerator)
