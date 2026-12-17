"""Bound the order-32768 groups of Frattini rank seven by their Frattini kernels."""

from collections import Counter
from functools import cache
from math import comb, log2, prod

from cohomology_12288 import gaussian, gl, order_three_actions
from corank_five_bounds import rank_one_action_bound
from corank_six_bounds import two_layer_rank_one_action_bound
from elementary_central_burnside import orbit_count, partitions
from mixed_16384 import ROWS
from rank_seven_16384 import bounded_rank_subgroups, subgroups_from_involutions


# The second count restricts the difference from the identity to an image of order at most four.
INVOLUTIONS = {
    "111113": (57600, 10264), "111122": (425984, 41624),
    "11114": (6016, 1624), "11123": (54528, 7576), "1115": (576, 248),
    "11222": (208896, 22296), "1124": (5504, 1176), "1133": (11904, 1496),
    "116": (80, 40), "1223": (33024, 3928), "125": (576, 184),
    "134": (1920, 248), "17": (16, 8), "2222": (85504, 8664),
    "224": (3200, 600), "233": (7680, 920), "26": (80, 32),
    "35": (288, 48), "44": (480, 16), "8": (4, 2),
}


def unitriangular_rank_counts(dimension):
    counts = [1] + [0] * dimension
    for size in range(dimension):
        next_counts = [0] * (dimension + 1)
        for rank in range(size // 2 + 1):
            image = 2**rank
            kernel = 2**(size - rank)
            next_counts[rank] += image * counts[rank]
            next_counts[rank + 1] += (kernel - image) * counts[rank]
        counts = next_counts
    return counts


def abelian_bound():
    rank_counts = unitriangular_rank_counts(8)
    total_involutions, small_involutions = sum(rank_counts), sum(rank_counts[:3])
    assert (total_involutions, small_involutions) == (618496, 56216)
    total = (
        orbit_count(7, 8)
        + subgroups_from_involutions(total_involutions) * 2**119
        + subgroups_from_involutions(small_involutions) * 2**154
        + 14 * 2**189
    )
    for partition in partitions(8):
        rank = len(partition)
        if rank == 8:
            continue
        if rank == 7:
            all_count, small_count = total_involutions, small_involutions
            high_exponent = 126
        else:
            all_count, small_count = INVOLUTIONS["".join(map(str, partition))]
            high_exponent = 133 if rank == 6 else 105 + 7 * rank
        total += subgroups_from_involutions(all_count) * 2**high_exponent
        total += subgroups_from_involutions(small_count) * 2**154

        sparse_count = min(small_count, 2 * (1 + (2**rank - 1)**2))
        sparse_exponent = 126 + 7 * min(rank, 5)
        if rank <= 6:
            sparse_exponent = max(sparse_exponent, rank * 28)
        total += subgroups_from_involutions(sparse_count) * 2**sparse_exponent

        multiplicities = Counter(partition)
        if len(multiplicities) == 2 and 1 in multiplicities:
            low = multiplicities[1]
            rank_one_actions = two_layer_rank_one_action_bound(rank - low, low)
        else:
            rank_one_actions = rank_one_action_bound(rank)
        total += rank_one_actions * 2**(147 + 7 * min(rank, 6))
        total += 2 * (2**(rank * 28) // prod(gl(m) for m in multiplicities.values()))
    return total


@cache
def lift_subgroups(kernel_exponent, image_rank):
    return sum(
        gaussian(kernel_exponent, rank) * 2**((kernel_exponent - rank) * image_rank)
        for rank in range(min(kernel_exponent, 7 - image_rank) + 1)
    )


@cache
def images_from_involutions(kernel_exponent, involutions):
    return sum(
        (prod(involutions - 2**j for j in range(rank)) // gl(rank))
        * lift_subgroups(kernel_exponent, rank)
        for rank in range(1, min(7, involutions.bit_length() - 1) + 1)
    )


@cache
def rank_one_images(kernel_exponent, center_rank, elementary):
    dimension = center_rank - int(elementary)
    return 2 * (2**center_rank - 1) * sum(
        gaussian(dimension, rank) * lift_subgroups(kernel_exponent, rank)
        for rank in range(1, min(7, dimension) + 1)
    )


def center_order_64(rank):
    kernel_exponent = 2 * rank - 1
    central_images = lift_subgroups(kernel_exponent, 0) + lift_subgroups(kernel_exponent, 1)
    total = central_images * 2**(28 * rank)
    total += images_from_involutions(kernel_exponent, 1952) * 2**98
    total += rank_one_images(kernel_exponent, rank, rank == 6) * 2**(105 + 7 * min(rank, 4))
    if rank < 6:
        involutions = 2 * (1 + (2**rank - 1)**2)
        exponent = 84 + 7 * min(rank, 3)
        if rank <= 4:
            exponent = max(exponent, 28 * rank)
        total += images_from_involutions(kernel_exponent, involutions) * 2**exponent
    return total


def nonabelian_bound():
    possible_centers = []
    for center_exponent in range(1, 5):
        quotient_exponent = 8 - center_exponent
        outer_exponent = 28 - quotient_exponent
        kernel_exponent = quotient_exponent * center_exponent
        kernel_exponent += comb(quotient_exponent, 2) - quotient_exponent
        total = bounded_rank_subgroups(outer_exponent) * 2**(28 * (center_exponent - 1))
        total += bounded_rank_subgroups(min(outer_exponent, kernel_exponent)) * 2**(28 * center_exponent)
        possible_centers.append(total)

    possible_centers.append(
        bounded_rank_subgroups(22) * 2**105 + bounded_rank_subgroups(13) * 2**112
    )
    possible_centers.append(
        bounded_rank_subgroups(25) * 2**70
        + bounded_rank_subgroups(15) * 2**140
        + rank_one_images(15, 5, True) * 2**105
    )
    possible_centers.extend(center_order_64(rank) for rank in range(1, 7))
    types = sum(ROWS[255][:2]) - sum(1 for _ in partitions(8))
    assert types == 56070
    return types * max(possible_centers)


def bound():
    return abelian_bound() + nonabelian_bound()


if __name__ == "__main__":
    result = bound()
    weighted = result * (2**7 + order_three_actions(7))
    print("Abelian bound", abelian_bound(), log2(abelian_bound()))
    print("Nonabelian bound", nonabelian_bound(), log2(nonabelian_bound()))
    print("Rank seven", result, log2(result))
    print("Weighted rank seven", weighted, log2(weighted))
    assert weighted < 2**239
