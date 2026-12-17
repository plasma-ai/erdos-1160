"""Bounds at order 16384 for Frattini ranks nine through eleven."""

from math import comb, log2

from cohomology_12288 import order_three_actions
from corank_four_bounds import elementary_action_subgroup_bound
from elementary_central_burnside import orbit_count


def rank_one_action_bound(rank):
    return 2 * (2**rank - 1) * elementary_action_subgroup_bound(rank)


def upper_rank_nine():
    rank = 9
    action_bound = elementary_action_subgroup_bound(10)
    exterior_dimension = comb(rank, 2)
    relation_dimension = comb(rank + 1, 2)

    elementary_central = orbit_count(rank, 5)
    elementary_rank_one = 8 * 2**(4 * exterior_dimension + 3 * rank)
    elementary_other = action_bound * 2**(3 * exterior_dimension + rank)

    abelian_other = 0
    for kernel_rank, types in enumerate((1, 2, 2, 1), 1):
        cyclic_cohomology_dimension = min(kernel_rank, 3)
        trivial_or_negation = 2 * 2**(kernel_rank * relation_dimension)
        rank_one = rank_one_action_bound(kernel_rank) * 2**(
            4 * exterior_dimension + cyclic_cohomology_dimension * rank
        )
        higher_rank = action_bound * 2**(
            3 * exterior_dimension + cyclic_cohomology_dimension * rank
        )
        abelian_other += types * (trivial_or_negation + rank_one + higher_rank)

    nonabelian = 44 * action_bound * 2**(3 * relation_dimension)
    return elementary_central + elementary_rank_one + elementary_other + abelian_other + nonabelian


def upper_rank_ten():
    rank = 10
    action_bound = elementary_action_subgroup_bound(6)
    elementary_central = orbit_count(rank, 4)
    abelian_other = 2 * 2**165 + 5 * action_bound * 2**155
    nonabelian = 9 * action_bound * 2**110
    return elementary_central + abelian_other + nonabelian


def upper_rank_eleven():
    rank = 11
    action_bound = elementary_action_subgroup_bound(3)
    elementary_central = orbit_count(rank, 3)
    elementary_noncentral = action_bound * 2**121
    abelian_other = 2 * action_bound * 2**132
    nonabelian = 2 * action_bound * 2**66
    return elementary_central + elementary_noncentral + abelian_other + nonabelian


def bounds():
    return {9: upper_rank_nine(), 10: upper_rank_ten(), 11: upper_rank_eleven()}


if __name__ == "__main__":
    all_bounds = bounds()
    assert all_bounds[9] < 2**183
    assert all_bounds[10] < 2**179
    assert all_bounds[11] < 2**159
    weighted = sum(
        value * (order_three_actions(rank) + 2**rank)
        for rank, value in all_bounds.items()
    )
    assert weighted < 2**193
    for rank, value in all_bounds.items():
        print(rank, value, round(log2(value), 6))
    print("Weighted sum", weighted, round(log2(weighted), 6))
