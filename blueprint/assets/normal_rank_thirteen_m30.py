"""Count middle-rank normal Sylow kernels at successive finite exponents."""

from functools import cache
from math import log2

import class_four_first_five_m30
import class_three_action_m30
import class_three_five_five_m30
import full_kernel_lifts_m30
import two_pivot_action_m30
from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from normal_rank_thirteen_m26 import refined_seed
from normal_rank_thirteen_m29 import class_three_seed as previous_class_three_seed
from normal_rank_thirteen_m29 import direct_seed as previous_direct_seed
from rank_four_pencil_m28 import extension_exponent
from rank_six_65536 import profiles


@cache
def central_lift_cost(rank, n, derived, group_class, first, target):
    if n == target:
        return 0
    following = (
        central_lift_cost(rank, n + 1, derived + 1, next_class, next_first, target)
        for next_class, next_first in profiles(n + 1, rank, derived + 1)
        if group_class <= next_class <= group_class + 1
        and first <= next_first <= first + (next_class == 2)
    )
    tail = max(following, default=-1)
    if tail < 0:
        return -1
    return extension_exponent(n, rank, derived, group_class, first) + tail


def central_lifts(rank, n, derived, group_class, first, target):
    cost = central_lift_cost(rank, n, derived, group_class, first, target)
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
def class_three_seed(rank, excess, derived, first):
    total = previous_class_three_seed(rank, excess, derived, first)
    if excess == 0 and derived - first >= 3:
        total = min(total, class_three_action_m30.bound(rank, derived, first))
        if (derived, first) == (10, 5):
            total = min(total, two_pivot_action_m30.bound(rank), class_three_five_five_m30.bound(rank))
    return total


def class_three_profiles(rank, seed_order, seed_count, target):
    for n in range(seed_order, target + 1):
        for excess in (0, 1):
            derived = n - rank - excess
            for group_class, first in profiles(n, rank, derived):
                if group_class != 3:
                    continue
                count = class_three_seed(rank, excess, derived, first)
                if n == seed_order:
                    count = min(count, seed_count)
                yield (n, derived, group_class, first), count * layer_lifts(
                    rank, n, derived, group_class, first, target, allow_same=False
                )


def excess_two_continuations(rank, n, group_class, target):
    elementary, mixed = full_kernel_lifts_m30.excess_two_seed_by_layer(rank, group_class)
    elementary_lifts = full_kernel_lifts_m30.grouped_lifts(
        rank, n, 8, group_class, 2, target, elementary_first=True
    )
    mixed_lifts = min(
        central_lifts(rank, n, 8, group_class, 2, target),
        full_kernel_lifts_m30.grouped_lifts(rank, n, 8, group_class, 2, target),
    )
    return elementary * elementary_lifts + mixed * mixed_lifts


@cache
def branch_bounds(rank, target):
    seed_order = rank + 10
    seed_count = refined_seed(rank)
    branches = dict(class_three_profiles(rank, seed_order, seed_count, target))
    ordinary = 0
    for derived in range(11):
        excess = 10 - derived
        for group_class, first in profiles(seed_order, rank, derived):
            key = (seed_order, derived, group_class, first)
            if excess <= 1:
                if group_class == 3:
                    continue
                multiplier = layer_lifts(rank, *key, target)
            else:
                multiplier = min(
                    central_lifts(rank, *key, target),
                    full_kernel_lifts_m30.grouped_lifts(rank, *key, target),
                )
            count = previous_direct_seed(rank, excess, derived, group_class, first, seed_count)
            if (derived, group_class, first) == (10, 4, 5):
                count = min(count, class_four_first_five_m30.bound(rank))
            if (derived, first) == (8, 2) and group_class in (3, 4):
                branches[key] = min(
                    count * multiplier, excess_two_continuations(rank, seed_order, group_class, target)
                )
            elif count < seed_count:
                branches[key] = multiplier * count
            else:
                ordinary = max(ordinary, multiplier)
    branches['ordinary'] = seed_count * ordinary
    branches['abelian above seed'] = sum(
        abelian_count(n, rank) * central_lifts(rank, n, 0, 1, 0, target)
        for n in range(seed_order + 1, target + 1)
    )
    return branches


def bound(rank, target):
    return sum(branch_bounds(rank, target).values()) * (2**rank + order_three_actions(rank))


if __name__ == '__main__':
    for exponent in range(30, 36):
        target = exponent - 2
        higman_rank = (2 * exponent - 1) // 3
        numerator, denominator = higman_lower(higman_rank, exponent - higman_rank)
        subtotal = sum(bound(rank, target) for rank in (12, 13))
        print(exponent, tuple(log2(bound(rank, target)) for rank in (12, 13)),
              subtotal * denominator / numerator, flush=True)
        if 256 * subtotal * denominator >= numerator:
            raise AssertionError('Ranks twelve and thirteen exceeded their combined comparison allowance')
