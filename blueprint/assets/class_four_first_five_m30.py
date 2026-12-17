"""Refine the class-four seed with first commutator rank five."""

from collections import Counter
from functools import cache
from math import comb, log2, prod

from abelian_262144 import involution_bound, profile_bound, read_profile_counts
from cyclic_four_large_m30 import bound as large_cyclic_bound
from nonabelian_class_four_m30 import bound as nonabelian_bound
from normal_rank_actions_m27 import class_four_large_action
from normal_rank_thirteen_m26 import exponent_eight_profiles
from rank_ten_4194304 import abelian_seeds


ELEMENTARY = (1,) * 10
ONE_CYCLIC_FOUR = (1,) * 8 + (2,)
TWO_CYCLIC_FOUR = (1,) * 6 + (2, 2)


def rank_two_action_types(rank):
    candidates = 2**11
    return sum(
        candidates**(size - 2) // prod(2**size - 2**j for j in range(2, size))
        for size in range(2, rank + 1)
    )


def two_cyclic_four_actions(rank):
    profiles = read_profile_counts()[TWO_CYCLIC_FOUR]
    scores = Counter()
    cap = 0
    for (fixed_rank, minus, plus), count in profiles.items():
        if not minus:
            continue
        exponent = comb(rank, 2) * fixed_rank + rank * (10 - minus - plus)
        scores[exponent] += count
        if fixed_rank < 8:
            cap = max(cap, exponent)
    cumulative = 1
    total = 0
    for exponent, count in sorted(scores.items(), reverse=True):
        cumulative += count
        if exponent <= cap:
            total += (involution_bound(cumulative, rank) - 1) * 2**exponent
    return total


@cache
def branch_bounds(rank):
    pair_actions = rank_two_action_types(rank) * 2**(8 * comb(rank, 2) + 6 * rank)
    compatible_flags = (2**5 - 1) * (2**3 - 1)
    elementary = pair_actions + class_four_large_action(rank, 5, False)
    cyclic_four = compatible_flags * pair_actions + large_cyclic_bound(rank)
    other_abelian = 0
    profiles = exponent_eight_profiles()
    for partition, count in abelian_seeds(rank).items():
        if partition in (ELEMENTARY, ONE_CYCLIC_FOUR, TWO_CYCLIC_FOUR):
            continue
        if partition in profiles:
            count = min(count, profile_bound(partition, profiles[partition], rank))
        other_abelian += count
    return elementary, cyclic_four, two_cyclic_four_actions(rank), other_abelian, nonabelian_bound(rank)


def bound(rank=13):
    return sum(branch_bounds(rank))


if __name__ == '__main__':
    total = bound()
    if total >= 2**747:
        raise AssertionError('The class-four seed exceeded its comparison allowance')
    print('Seed branch exponents', [log2(count) for count in branch_bounds(13)])
    print('Class-four first-rank-five seed exponent', log2(total))
