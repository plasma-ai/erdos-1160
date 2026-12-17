"""The rank-ten and rank-eleven normal Sylow bounds at order 3*2^24."""

from functools import cache
from math import comb, log2

from class_three_rank_action_m26 import bound as class_three_seed
from cohomology_12288 import abelian_count, order_three_actions
from normal_class_three_m26 import whole_layer_count
from normal_elementary_lifts_m26 import elementary_lifts
from normal_rank_ten_m25 import extension_exponent
from normal_rank_thirteen_m26 import refined_seed
from rank_six_65536 import profiles
from rank_two_slack_two_m26 import bound as two_slack_rank_two_seed


TARGET = 24


def lift_exponent(n, d, k, group_class, first):
    exponent = extension_exponent(n, d, k, group_class, first)
    if n - d - k == 2 and group_class >= 3 and first == 1:
        exponent = min(exponent, comb(d + 1, 2) + k + 1)
    return exponent


@cache
def lift_cost(n, d, k, group_class, first):
    if n == TARGET:
        return 0
    tail = max((
        lift_cost(n + 1, d, k + 1, next_class, next_first)
        for next_class, next_first in profiles(n + 1, d, k + 1)
        if group_class <= next_class <= group_class + 1
        and first <= next_first <= first + (next_class == 2)
    ), default=-1)
    return lift_exponent(n, d, k, group_class, first) + tail if tail >= 0 else -1


def descendants(seed_count, n, d, k, group_class, first):
    exponent = lift_cost(n, d, k, group_class, first)
    return seed_count * 2**exponent if exponent >= 0 else 0


def class_three_bounds(d, seed_order, seed_count):
    branches = {}
    for n in range(seed_order, TARGET + 1):
        k = n - d
        for group_class, first in profiles(n, d, k):
            if group_class != 3:
                continue
            count = whole_layer_count(d, 0, k, group_class, first)
            if k - first >= 3:
                count = min(count, class_three_seed(d, k, first))
            if n == seed_order:
                count = min(count, seed_count)
            multiplier = elementary_lifts(n, d, k, group_class, first, TARGET, False)
            branches[n, k, group_class, first] = count * multiplier
    return branches


@cache
def branch_bounds(d):
    seed_order = d + 10
    seed_count = refined_seed(d)
    ordinary_multiplier = 0
    branches = class_three_bounds(d, seed_order, seed_count)
    for k in range(11):
        if k == 9:
            continue
        for group_class, first in profiles(seed_order, d, k):
            profile = (k, group_class, first)
            if k == 10:
                if group_class == 3:
                    continue
                multiplier = elementary_lifts(seed_order, d, *profile, TARGET)
            else:
                multiplier = descendants(1, seed_order, d, *profile)
            if profile == (8, 3, 2):
                branches[profile] = two_slack_rank_two_seed(d) * multiplier
            else:
                ordinary_multiplier = max(ordinary_multiplier, multiplier)
    branches['ordinary'] = seed_count * ordinary_multiplier
    derived = TARGET - d - 1
    branches['excess one'] = sum(
        whole_layer_count(d, 1, derived, group_class, first)
        for group_class, first in profiles(TARGET, d, derived)
    )
    branches['abelian'] = sum(
        descendants(abelian_count(n, d), n, d, 0, 1, 0)
        for n in range(seed_order + 1, TARGET + 1)
    )
    return branches


def bound(d):
    return sum(branch_bounds(d).values()) * (2**d + order_three_actions(d))


if __name__ == '__main__':
    for rank in (10, 11):
        weight = log2(2**rank + order_three_actions(rank))
        print(rank, log2(bound(rank)))
        largest = sorted(
            ((log2(count) + weight, str(key)) for key, count in branch_bounds(rank).items() if count),
            reverse=True,
        )
        print('Largest weighted branch exponents', largest[:6])
