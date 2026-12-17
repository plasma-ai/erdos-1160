"""Bound the rank-fourteen normal-Sylow contribution at order 3*2^25."""

from functools import cache
from math import comb, log2

from class_three_rank_action_m26 import bound as class_three_seed
from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from normal_middle_ranks_m26 import lift_exponent
from normal_rank_thirteen_m26 import refined_seed
from rank_four_class_four_m26 import bound as class_four_seed
from rank_six_65536 import profiles
from rank_two_slack_two_m26 import bound as slack_two_seed


D = 14
SEED = 24


@cache
def branch_bounds():
    seed = refined_seed(D)
    noncentral_seed = seed - gaussian(comb(D + 1, 2), 10)
    exceptions = {
        (10, 3, 4): class_three_seed(D, 10, 4),
        (10, 3, 5): class_three_seed(D, 10, 5),
        (10, 4, 4): class_four_seed(D, 4),
        (8, 3, 2): slack_two_seed(D),
    }
    ordinary_costs = {False: -1, True: -1}
    terms = {}
    for k in range(SEED - D + 1):
        for group_class, first in profiles(SEED, D, k):
            profile = k, group_class, first
            exponent = lift_exponent(SEED, D, *profile)
            if profile in exceptions:
                terms[profile] = exceptions[profile] * 2**exponent
            else:
                has_higher_class = group_class >= 3
                ordinary_costs[has_higher_class] = max(ordinary_costs[has_higher_class], exponent)
    terms['class at most two'] = seed * 2**ordinary_costs[False]
    terms['other higher class'] = noncentral_seed * 2**ordinary_costs[True]
    terms['abelian target'] = abelian_count(SEED + 1, D)
    return terms


def bound():
    return sum(branch_bounds().values()) * (2**D + order_three_actions(D))


if __name__ == '__main__':
    total = bound()
    numerator, denominator = higman_lower(17, 10)
    if 2**13 * total * denominator >= numerator:
        raise AssertionError('The rank-fourteen subtotal exceeded its comparison allowance')
    weight = log2(2**D + order_three_actions(D))
    for label, count in branch_bounds().items():
        print(label, log2(count) + weight)
    print('Weighted rank-fourteen exponent', log2(total))
