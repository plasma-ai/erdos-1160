"""Normal Sylow counts at ranks ten and eleven for order 3*2^25."""

from functools import cache
from math import log2
from unittest.mock import patch

import normal_middle_ranks_m26 as previous
from cohomology_12288 import abelian_count, order_three_actions
from normal_class_three_m26 import whole_layer_count
from normal_elementary_lifts_m26 import elementary_lifts
from normal_rank_actions_m27 import class_four_seed, class_three_seed
from normal_rank_thirteen_m26 import refined_seed
from rank_six_65536 import profiles
from rank_two_slack_two_m26 import bound as two_slack_rank_two_seed


TARGET = 25


@cache
def branch_bounds(d):
    n = d + 10
    seed_count = refined_seed(d)
    ordinary_multiplier = 0
    previous.lift_cost.cache_clear()
    try:
        with patch.multiple(previous, TARGET=TARGET, class_three_seed=class_three_seed):
            branches = previous.class_three_bounds(d, n, seed_count)
            for derived in range(11):
                if derived == 9:
                    continue
                for group_class, first in profiles(n, d, derived):
                    profile = derived, group_class, first
                    if derived == 10:
                        if group_class == 3:
                            continue
                        multiplier = elementary_lifts(n, d, *profile, TARGET)
                    else:
                        multiplier = previous.descendants(1, n, d, *profile)
                    if profile == (8, 3, 2):
                        branches[profile] = two_slack_rank_two_seed(d) * multiplier
                    elif profile == (10, 4, 4):
                        branches[profile] = min(seed_count, class_four_seed(d, first)) * multiplier
                    else:
                        ordinary_multiplier = max(ordinary_multiplier, multiplier)
            branches['abelian'] = sum(
                previous.descendants(abelian_count(order, d), order, d, 0, 1, 0)
                for order in range(n + 1, TARGET + 1)
            )
    finally:
        previous.lift_cost.cache_clear()

    branches['ordinary'] = seed_count * ordinary_multiplier
    derived = TARGET - d - 1
    branches['excess one'] = sum(
        whole_layer_count(d, 1, derived, group_class, first)
        for group_class, first in profiles(TARGET, d, derived)
    )
    return branches


def bound(d):
    return sum(branch_bounds(d).values()) * (2**d + order_three_actions(d))


if __name__ == '__main__':
    for rank in (10, 11):
        weight = log2(2**rank + order_three_actions(rank))
        print('Rank', rank, 'weighted exponent', log2(bound(rank)))
        largest = sorted(
            ((log2(count) + weight, str(key)) for key, count in branch_bounds(rank).items() if count),
            reverse=True,
        )
        print('Largest weighted branch exponents', largest[:6])
