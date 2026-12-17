"""Upper bounds for Frattini ranks eight through sixteen at order 65536."""

from collections import Counter
from functools import cache
from math import comb, log2, prod


from cohomology_12288 import gaussian, gl, order_three_actions
from corank_five_bounds import rank_one_action_bound
from corank_six_bounds import two_layer_rank_one_action_bound
from elementary_central_burnside import orbit_count, partitions
from high_rank_32768 import abelian_bound, nonabelian_bound
from rank_seven_16384 import bounded_rank_subgroups, subgroups_from_involutions
from rank_seven_32768 import INVOLUTIONS, unitriangular_rank_counts


RANK = 8
EXTERIOR = comb(RANK, 2)
RELATIONS = comb(RANK + 1, 2)


def abelian_order_256():
    rank_counts = unitriangular_rank_counts(8)
    all_involutions, small_involutions = sum(rank_counts), sum(rank_counts[:3])
    assert (all_involutions, small_involutions) == (618496, 56216)
    total = orbit_count(RANK, RANK)
    total += subgroups_from_involutions(all_involutions, RANK) * 2**(5 * EXTERIOR + 2 * RANK)
    total += subgroups_from_involutions(small_involutions, RANK) * 2**(6 * EXTERIOR + 4 * RANK)
    total += 14 * 2**(7 * EXTERIOR + 6 * RANK)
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
        total += subgroups_from_involutions(all_count, RANK) * 2**(5 * EXTERIOR + cyclic_exponent * RANK)
        total += subgroups_from_involutions(small_count, RANK) * 2**(6 * EXTERIOR + 4 * RANK)

        sparse_count = min(small_count, 2 * (1 + (2**rank - 1)**2))
        sparse_exponent = 6 * EXTERIOR + min(rank, 5) * RANK
        if rank <= 6:
            sparse_exponent = max(sparse_exponent, rank * RELATIONS)
        total += subgroups_from_involutions(sparse_count, RANK) * 2**sparse_exponent

        multiplicities = Counter(partition)
        if len(multiplicities) == 2 and 1 in multiplicities:
            low = multiplicities[1]
            rank_one_actions = two_layer_rank_one_action_bound(rank - low, low)
        else:
            rank_one_actions = rank_one_action_bound(rank)
        total += rank_one_actions * 2**(7 * EXTERIOR + min(rank, 6) * RANK)
        total += 2 * (2**(rank * RELATIONS) // prod(gl(m) for m in multiplicities.values()))
    return total


@cache
def lift_subgroups(kernel_exponent, image_rank):
    return sum(
        gaussian(kernel_exponent, rank) * 2**((kernel_exponent - rank) * image_rank)
        for rank in range(min(kernel_exponent, RANK - image_rank) + 1)
    )


@cache
def images_from_involutions(kernel_exponent, involutions):
    return sum(
        (prod(involutions - 2**j for j in range(rank)) // gl(rank))
        * lift_subgroups(kernel_exponent, rank)
        for rank in range(1, min(RANK, involutions.bit_length() - 1) + 1)
    )


@cache
def rank_one_images(kernel_exponent, center_rank, elementary):
    dimension = center_rank - int(elementary)
    return 2 * (2**center_rank - 1) * sum(
        gaussian(dimension, rank) * lift_subgroups(kernel_exponent, rank)
        for rank in range(1, min(RANK, dimension) + 1)
    )


def center_order_64(rank):
    kernel_exponent = 2 * rank - 1
    central_images = lift_subgroups(kernel_exponent, 0) + lift_subgroups(kernel_exponent, 1)
    total = central_images * 2**(RELATIONS * rank)
    total += images_from_involutions(kernel_exponent, 1952) * 2**(4 * EXTERIOR + 2 * RANK)
    total += rank_one_images(kernel_exponent, rank, rank == 6) * 2**(
        5 * EXTERIOR + min(rank, 4) * RANK
    )
    if rank < 6:
        involutions = 2 * (1 + (2**rank - 1)**2)
        exponent = 4 * EXTERIOR + min(rank, 3) * RANK
        if rank <= 4:
            exponent = max(exponent, RELATIONS * rank)
        total += images_from_involutions(kernel_exponent, involutions) * 2**exponent
    return total


def nonabelian_order_256():
    possible_centers = []
    for center_exponent in range(1, 5):
        quotient_exponent = 8 - center_exponent
        outer_exponent = 28 - quotient_exponent
        kernel_exponent = quotient_exponent * center_exponent
        kernel_exponent += comb(quotient_exponent, 2) - quotient_exponent
        total = bounded_rank_subgroups(outer_exponent, RANK) * 2**(
            RELATIONS * (center_exponent - 1)
        )
        total += bounded_rank_subgroups(min(outer_exponent, kernel_exponent), RANK) * 2**(
            RELATIONS * center_exponent
        )
        possible_centers.append(total)

    possible_centers.append(
        bounded_rank_subgroups(22, RANK) * 2**(4 * EXTERIOR + 3 * RANK)
        + bounded_rank_subgroups(13, RANK) * 2**(4 * RELATIONS)
    )
    possible_centers.append(
        bounded_rank_subgroups(25, RANK) * 2**(3 * EXTERIOR + RANK)
        + bounded_rank_subgroups(15, RANK) * 2**(5 * RELATIONS)
        + rank_one_images(15, 5, True) * 2**(4 * EXTERIOR + 3 * RANK)
    )
    possible_centers.extend(center_order_64(rank) for rank in range(1, 7))
    return 56070 * max(possible_centers)


@cache
def bounds():
    result = {8: abelian_order_256() + nonabelian_order_256()}
    for rank in range(9, 14):
        corank = 16 - rank
        result[rank] = abelian_bound(rank, corank) + nonabelian_bound(rank, corank)
    result.update({14: 2**136, 15: 2**18, 16: 1})
    return result


def weighted_bound():
    return sum(
        value * (2**rank + order_three_actions(rank))
        for rank, value in bounds().items()
    )


if __name__ == "__main__":
    for rank, value in bounds().items():
        print(rank, value, log2(value))
    result = weighted_bound()
    assert result < 2**287
    print("Weighted bound", result, log2(result))
