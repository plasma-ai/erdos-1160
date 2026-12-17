"""Count high-rank kernels of order 131072 or 262144."""

from collections import Counter
from functools import cache
from math import comb, log2, prod

from cohomology_12288 import gaussian, gl, order_three_actions
from corank_five_bounds import rank_one_action_bound
from corank_six_bounds import two_layer_rank_one_action_bound
from elementary_central_burnside import orbit_count, partitions
from high_rank_32768 import abelian_bound, nonabelian_bound
from mixed_16384 import ROWS
from rank_seven_16384 import bounded_rank_subgroups, subgroups_from_involutions
from rank_seven_32768 import INVOLUTIONS, unitriangular_rank_counts


def abelian_order_256(generator_rank):
    exterior = comb(generator_rank, 2)
    relations = comb(generator_rank + 1, 2)
    rank_counts = unitriangular_rank_counts(8)
    all_involutions, small_involutions = sum(rank_counts), sum(rank_counts[:3])
    assert (all_involutions, small_involutions) == (618496, 56216)
    total = orbit_count(generator_rank, 8)
    total += subgroups_from_involutions(all_involutions, generator_rank) * 2**(5 * exterior + 2 * generator_rank)
    total += subgroups_from_involutions(small_involutions, generator_rank) * 2**(6 * exterior + 4 * generator_rank)
    total += 14 * 2**(7 * exterior + 6 * generator_rank)
    for partition in partitions(8):
        rank = len(partition)
        if rank == 8:
            continue
        if rank == 7:
            all_count, small_count = all_involutions, small_involutions
            cyclic_exponent = 3
        else:
            all_count, small_count = INVOLUTIONS["".join(map(str, partition))]
            cyclic_exponent = 4 if rank == 6 else rank
        total += subgroups_from_involutions(all_count, generator_rank) * 2**(5 * exterior + cyclic_exponent * generator_rank)
        total += subgroups_from_involutions(small_count, generator_rank) * 2**(6 * exterior + 4 * generator_rank)

        sparse_count = min(small_count, 2 * (1 + (2**rank - 1)**2))
        sparse_exponent = 6 * exterior + min(rank, 5) * generator_rank
        if rank <= 6:
            sparse_exponent = max(sparse_exponent, rank * relations)
        total += subgroups_from_involutions(sparse_count, generator_rank) * 2**sparse_exponent

        multiplicities = Counter(partition)
        if len(multiplicities) == 2 and 1 in multiplicities:
            low = multiplicities[1]
            rank_one_actions = two_layer_rank_one_action_bound(rank - low, low)
        else:
            rank_one_actions = rank_one_action_bound(rank)
        total += rank_one_actions * 2**(7 * exterior + min(rank, 6) * generator_rank)
        total += 2 * (2**(rank * relations) // prod(gl(m) for m in multiplicities.values()))
    return total


@cache
def lift_subgroups(generator_rank, kernel_exponent, image_rank):
    return sum(
        gaussian(kernel_exponent, rank) * 2**((kernel_exponent - rank) * image_rank)
        for rank in range(min(kernel_exponent, generator_rank - image_rank) + 1)
    )


@cache
def images_from_involutions(generator_rank, kernel_exponent, involutions):
    return sum(
        (prod(involutions - 2**j for j in range(rank)) // gl(rank))
        * lift_subgroups(generator_rank, kernel_exponent, rank)
        for rank in range(1, min(generator_rank, involutions.bit_length() - 1) + 1)
    )


@cache
def rank_one_images(generator_rank, kernel_exponent, center_rank, elementary):
    dimension = center_rank - int(elementary)
    return 2 * (2**center_rank - 1) * sum(
        gaussian(dimension, rank) * lift_subgroups(generator_rank, kernel_exponent, rank)
        for rank in range(1, min(generator_rank, dimension) + 1)
    )


def center_order_64(generator_rank, rank):
    exterior = comb(generator_rank, 2)
    relations = comb(generator_rank + 1, 2)
    kernel_exponent = 2 * rank - 1
    central_images = lift_subgroups(generator_rank, kernel_exponent, 0) + lift_subgroups(generator_rank, kernel_exponent, 1)
    total = central_images * 2**(relations * rank)
    total += images_from_involutions(generator_rank, kernel_exponent, 1952) * 2**(4 * exterior + 2 * generator_rank)
    total += rank_one_images(generator_rank, kernel_exponent, rank, rank == 6) * 2**(
        5 * exterior + min(rank, 4) * generator_rank
    )
    if rank < 6:
        involutions = 2 * (1 + (2**rank - 1)**2)
        exponent = 4 * exterior + min(rank, 3) * generator_rank
        if rank <= 4:
            exponent = max(exponent, relations * rank)
        total += images_from_involutions(generator_rank, kernel_exponent, involutions) * 2**exponent
    return total


def nonabelian_order_256(generator_rank):
    exterior = comb(generator_rank, 2)
    relations = comb(generator_rank + 1, 2)
    possible_centers = []
    for center_exponent in range(1, 5):
        quotient_exponent = 8 - center_exponent
        outer_exponent = 28 - quotient_exponent
        kernel_exponent = quotient_exponent * center_exponent
        kernel_exponent += comb(quotient_exponent, 2) - quotient_exponent
        total = bounded_rank_subgroups(outer_exponent, generator_rank) * 2**(
            relations * (center_exponent - 1)
        )
        total += bounded_rank_subgroups(min(outer_exponent, kernel_exponent), generator_rank) * 2**(
            relations * center_exponent
        )
        possible_centers.append(total)

    possible_centers.append(
        bounded_rank_subgroups(22, generator_rank) * 2**(4 * exterior + 3 * generator_rank)
        + bounded_rank_subgroups(13, generator_rank) * 2**(4 * relations)
    )
    possible_centers.append(
        bounded_rank_subgroups(25, generator_rank) * 2**(3 * exterior + generator_rank)
        + bounded_rank_subgroups(15, generator_rank) * 2**(5 * relations)
        + rank_one_images(generator_rank, 15, 5, True) * 2**(4 * exterior + 3 * generator_rank)
    )
    possible_centers.extend(center_order_64(generator_rank, rank) for rank in range(1, 7))
    types = sum(ROWS[255][:2]) - sum(1 for _ in partitions(8))
    assert types == 56070
    return types * max(possible_centers)


@cache
def bounds(first_rank=9):
    exponent = first_rank + 8
    result = {
        first_rank: abelian_order_256(first_rank) + nonabelian_order_256(first_rank)
    }
    for rank in range(first_rank + 1, exponent - 2):
        corank = exponent - rank
        result[rank] = abelian_bound(rank, corank) + nonabelian_bound(rank, corank)
    rank = exponent - 2
    one_dimensional_frattini = (rank // 2 + 1) * 2**rank
    result[rank] = one_dimensional_frattini * 2**(comb(rank + 1, 2) + rank)
    rank += 1
    result[rank] = (rank // 2 + 1) * 2**rank
    result[exponent] = 1
    return result


def weighted_bound(first_rank=9):
    return sum(
        count * (2**rank + order_three_actions(rank))
        for rank, count in bounds(first_rank).items()
    )


if __name__ == "__main__":
    for rank, count in bounds().items():
        weight = 2**rank + order_three_actions(rank)
        print(rank, count, round(log2(count * weight), 6))
    result = weighted_bound()
    assert result < 2**345
    print("Weighted bound", result, log2(result))
