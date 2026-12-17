"""Bounds for the Frattini ranks eight through twelve at order 32768."""

from collections import Counter
from math import comb, log2, prod

from cohomology_12288 import gaussian, gl, order_three_actions
from corank_five_bounds import rank_one_action_bound
from corank_six_bounds import two_layer_rank_one_action_bound, unitriangular_involutions
from elementary_central_burnside import orbit_count, partitions
from mixed_16384 import ROWS
from rank_seven_16384 import (
    ABELIAN_INVOLUTIONS,
    bounded_rank_subgroups,
    subgroups_from_involutions,
)


INVOLUTIONS_AT_128 = dict(ABELIAN_INVOLUTIONS)


def involution_count(partition):
    if sum(partition) == 7:
        return INVOLUTIONS_AT_128["".join(map(str, partition))]
    if sum(partition) == 6 and len(partition) >= 5:
        return unitriangular_involutions(6)
    return None


def abelian_bound(d, w):
    exterior = comb(d, 2)
    relations = comb(d + 1, 2)
    total = orbit_count(d, w)
    for partition in partitions(w):
        rank = len(partition)
        if w >= 4:
            involutions = involution_count(partition)
            if involutions is None:
                sylow_log = rank * (w - rank) + comb(rank, 2)
                actions = bounded_rank_subgroups(sylow_log, d)
            else:
                actions = subgroups_from_involutions(involutions, d)
            total += actions * 2**((w - 2) * exterior + (w - 4) * d)

        if rank == w:
            total += 2 * (rank - 1) * 2**((w - 1) * exterior + (w - 2) * d)
            continue

        automorphism_image = prod(gl(multiplicity) for multiplicity in Counter(partition).values())
        total += 2 * (2**(rank * relations) // automorphism_image)

        involutions = 2 * (1 + (2**rank - 1)**2)
        sparse_exponent = (w - 2) * exterior + min(rank, w - 3) * d
        if w - rank >= 2:
            sparse_exponent = max(sparse_exponent, rank * relations)
        total += subgroups_from_involutions(involutions, d) * 2**sparse_exponent

        multiplicities = Counter(partition)
        if len(multiplicities) == 2 and 1 in multiplicities:
            low = multiplicities[1]
            rank_one_actions = two_layer_rank_one_action_bound(rank - low, low)
        else:
            rank_one_actions = rank_one_action_bound(rank)
        rank_one_exponent = (w - 1) * exterior + min(rank, w - 2) * d
        total += rank_one_actions * 2**rank_one_exponent
    return total


def nonabelian_bound(d, w):
    exterior = comb(d, 2)
    relations = comb(d + 1, 2)
    types = sum(ROWS[2**w - 1][:2]) - sum(1 for _ in partitions(w))
    if w <= 6:
        ordinary = bounded_rank_subgroups(comb(w, 2), d) * 2**((w - 3) * relations)
        center_fixed = bounded_rank_subgroups(2 * w - 5, d) * 2**((w - 2) * relations)
        return types * (ordinary + center_fixed)

    small_center = bounded_rank_subgroups(17, d) * 2**(3 * relations)

    center_sixteen = bounded_rank_subgroups(18, d) * 2**(3 * relations)
    center_sixteen += bounded_rank_subgroups(12, d) * 2**(4 * relations)

    non_elementary_center = bounded_rank_subgroups(17, d) * 2**(4 * exterior + 3 * d)
    non_elementary_center += bounded_rank_subgroups(8, d) * 2**(4 * relations)

    elementary_center = bounded_rank_subgroups(19, d) * 2**(3 * exterior + d)
    elementary_center += bounded_rank_subgroups(9, d) * 2**(5 * relations)
    rank_one_images = 2 * 31 * bounded_rank_subgroups(4, d)
    most_lifts = max(
        sum(
            gaussian(9, kernel_rank) * 2**((9 - kernel_rank) * image_rank)
            for kernel_rank in range(min(9, d - image_rank) + 1)
        )
        for image_rank in range(1, 5)
    )
    elementary_center += rank_one_images * most_lifts * 2**(4 * exterior + 3 * d)
    return types * max(small_center, center_sixteen, non_elementary_center, elementary_center)


def bounds():
    return {d: abelian_bound(d, 15 - d) + nonabelian_bound(d, 15 - d) for d in range(8, 13)}


if __name__ == "__main__":
    all_bounds = bounds()
    for d, value in all_bounds.items():
        print(d, value, round(log2(value), 6))
    weighted = sum(value * (2**d + order_three_actions(d)) for d, value in all_bounds.items())
    assert weighted < 2**236
    print("Weighted sum", weighted, round(log2(weighted), 6))
