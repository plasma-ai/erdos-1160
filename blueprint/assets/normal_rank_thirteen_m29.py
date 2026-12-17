"""Bound the middle normal Sylow contributions to order 3*2^27."""

from functools import cache
from itertools import combinations
from math import comb, log2

import class_four_excess_two_m29
import narrow_third_layer_m29
import normalized_class_three_m29
import normal_rank_actions_m27
import rank_two_pivot_seed_m28
from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from elementary_central_burnside import partitions
from grouped_larger_excess_m29 import grouped_lifts
from normal_class_three_m26 import whole_layer_count
from normal_rank_thirteen_m26 import refined_seed
from normal_rank_thirteen_m28 import direct_seed as previous_direct_seed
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
    if tail < 0:
        return -1
    return extension_exponent(n, rank, derived, group_class, first) + tail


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


def class_three_seed(rank, excess, derived, first):
    total = whole_layer_count(rank, excess, derived, 3, first)
    if excess == 0:
        if derived - first <= 2:
            return min(total, narrow_third_layer_m29.bound(rank, derived, first))
        if (derived, first) == (10, 4):
            return min(total, rank_two_pivot_seed_m28.bound(rank))
        if (derived, first) == (10, 5):
            return min(total, normalized_class_three_m29.bound(rank))
        return min(total, normal_rank_actions_m27.class_three_seed(rank, derived, first))
    return total


def class_three_profiles(rank, seed_order, seed_count):
    for n in range(seed_order, TARGET + 1):
        for excess in (0, 1):
            derived = n - rank - excess
            for group_class, first in profiles(n, rank, derived):
                if group_class != 3:
                    continue
                count = class_three_seed(rank, excess, derived, first)
                if n == seed_order:
                    count = min(count, seed_count)
                yield (n, derived, group_class, first), count * layer_lifts(
                    rank, n, derived, group_class, first, allow_same=False
                )


@cache
def class_two_seed(rank, excess, derived, first):
    kernels = tuple(p for p in partitions(derived) if len(p) == first)
    total = 0
    for parts in partitions(excess):
        if len(parts) > rank:
            continue
        abelianization = (1,) * (rank - len(parts)) + tuple(part + 1 for part in parts)
        exterior = sorted(min(a, b) for a, b in combinations(abelianization, 2))
        capacity = exterior[-first:]
        for kernel in kernels:
            if any(a > b for a, b in zip(kernel, capacity, strict=True)):
                continue
            if kernel[-1] == 1:
                total += gaussian(comb(rank + 1, 2), first)
            else:
                dimension = sum(min(a, b) for a in (*abelianization, *exterior) for b in kernel)
                total += 2**dimension
    return total


def direct_seed(rank, excess, derived, group_class, first, seed_count):
    if excess >= 2 and group_class == 2:
        return class_two_seed(rank, excess, derived, first)
    if (excess, derived, group_class, first) == (2, 8, 4, 2):
        return class_four_excess_two_m29.bound(rank)
    return previous_direct_seed(rank, excess, derived, group_class, first, seed_count)


@cache
def branch_bounds(rank):
    seed_order = rank + 10
    seed_count = refined_seed(rank)
    branches = dict(class_three_profiles(rank, seed_order, seed_count))
    ordinary = 0
    for derived in range(11):
        excess = 10 - derived
        for group_class, first in profiles(seed_order, rank, derived):
            key = (seed_order, derived, group_class, first)
            if excess <= 1:
                if group_class == 3:
                    continue
                multiplier = layer_lifts(rank, *key)
            else:
                multiplier = min(central_lifts(rank, *key), grouped_lifts(rank, *key, TARGET))
            count = direct_seed(rank, excess, derived, group_class, first, seed_count)
            if count < seed_count:
                branches[key] = multiplier * count
            else:
                ordinary = max(ordinary, multiplier)
    branches['ordinary'] = seed_count * ordinary
    branches['abelian above seed'] = sum(
        abelian_count(n, rank) * central_lifts(rank, n, 0, 1, 0)
        for n in range(seed_order + 1, TARGET + 1)
    )
    return branches


def bound(rank=13):
    return sum(branch_bounds(rank).values()) * (2**rank + order_three_actions(rank))


if __name__ == '__main__':
    numerator, denominator = higman_lower(19, 10)
    subtotal = sum(bound(rank) for rank in (12, 13))
    for rank in (12, 13):
        weight = 2**rank + order_three_actions(rank)
        largest = sorted(
            (log2(weight * count), str(profile)) for profile, count in branch_bounds(rank).items() if count
        )[-6:]
        print('Rank and weighted exponent', rank, log2(bound(rank)))
        print('Largest weighted branches', largest[::-1])
    print('Share of Higman lower bound', subtotal * denominator / numerator)
    if 16384 * subtotal * denominator >= numerator:
        raise AssertionError('Ranks twelve and thirteen exceeded their combined comparison allowance')
