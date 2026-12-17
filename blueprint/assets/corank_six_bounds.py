"""Bound the Frattini rank-eight group count at order 16384."""

from math import comb, log2, prod

from cohomology_12288 import gl, order_three_actions
from corank_five_bounds import bounds, rank_one_action_bound
from corank_four_bounds import elementary_action_subgroup_bound
from elementary_central_burnside import orbit_count


def involution_subgroup_bound(number):
    return sum(
        prod(number - 2**j for j in range(rank)) // gl(rank)
        for rank in range(number.bit_length())
    )


def unitriangular_involutions(dimension):
    counts = [1] + [0] * dimension
    for size in range(dimension):
        next_counts = [0] * (dimension + 1)
        for rank in range(size // 2 + 1):
            image_size = 2**rank
            kernel_size = 2**(size - rank)
            next_counts[rank] += counts[rank] * image_size
            next_counts[rank + 1] += counts[rank] * (kernel_size - image_size)
        counts = next_counts
    return sum(counts)


def two_layer_rank_one_action_bound(high, low):
    return 2 * (2 * high * (low + 1) + (high + 1) * low - 2)


def upper_rank_eight():
    d, w = 8, 6
    exterior_dimension = comb(d, 2)
    relation_dimension = comb(d + 1, 2)
    involution_bound = involution_subgroup_bound(unitriangular_involutions(6))

    elementary_central = orbit_count(d, w)
    elementary_other = involution_bound * 2**128 + 10 * 2**172

    abelian_other = 0
    for kernel_rank, types in enumerate((1, 3, 3, 2, 1), 1):
        outer_log_two_part = kernel_rank * (w - kernel_rank) + comb(kernel_rank, 2)
        action_bound = elementary_action_subgroup_bound(outer_log_two_part)
        if kernel_rank == 5:
            action_bound = involution_bound
        both_images_large = action_bound * 2**128

        sparse_involutions = 2 * (1 + (2**kernel_rank - 1)**2)
        sparse_actions = involution_subgroup_bound(sparse_involutions)
        sparse_exponent = 136 if kernel_rank == 5 else 144
        one_image_large = sparse_actions * 2**sparse_exponent

        trivial_or_negation = 2 * 2**(relation_dimension * kernel_rank)
        abelian_other += types * (both_images_large + one_image_large + trivial_or_negation)

        if kernel_rank == 4:
            rank_one_actions = (
                two_layer_rank_one_action_bound(1, 3)
                + two_layer_rank_one_action_bound(2, 2)
            )
        elif kernel_rank == 5:
            rank_one_actions = two_layer_rank_one_action_bound(1, 4)
        else:
            rank_one_actions = types * rank_one_action_bound(kernel_rank)
        abelian_other += rank_one_actions * 2**(
            (w - 1) * exterior_dimension + min(kernel_rank, 4) * d
        )

    nonabelian = 256 * (
        elementary_action_subgroup_bound(15) * 2**108
        + elementary_action_subgroup_bound(7) * 2**144
    )
    return elementary_central + elementary_other + abelian_other + nonabelian


if __name__ == "__main__":
    assert unitriangular_involutions(6) == 1952
    rank_eight = upper_rank_eight()
    assert rank_eight < 2**183
    all_bounds = {8: rank_eight, **bounds()}
    weighted = sum(
        value * (order_three_actions(rank) + 2**rank)
        for rank, value in all_bounds.items()
    )
    assert weighted < 2**193
    print(8, rank_eight, round(log2(rank_eight), 6))
    print("Weighted sum at ranks eight through eleven", weighted, round(log2(weighted), 6))
