"""Count class-three seeds up to basis changes in the kernel of the action."""

from functools import cache
from math import comb, prod

from class_three_action_m30 import norm_rank as minimum_norm_rank
from class_three_action_m30 import pivot_neighbors
from cohomology_12288 import gaussian, gl
from normalized_class_three_m29 import orbit_counts as rank_five_orbits
from normalized_class_three_m29 import pivot_neighbors as rank_five_neighbors
from rank_seven_65536 import basis_bound
from rectangular_pivot_m30 import orbit_counts


@cache
def extensions(rank, size, derived, action_rank, norm_rank, quadratic=False):
    inactive = rank - size
    exponent = (derived - action_rank) * comb(rank, 2)
    exponent += rank * (derived - action_rank - norm_rank)
    if quadratic:
        forms = 1 + 2 * (inactive // 2) + (inactive + 1) // 2
        return forms * 2**(exponent - comb(inactive + 1, 2))
    return (inactive // 2 + 1) * 2**(exponent - comb(inactive, 2))


def rank_one_actions(rank, derived, first):
    width = derived - first
    if width == 1:
        total = 0
        for size in range(1, min(first, rank) + 1):
            total += extensions(rank, size, derived, 1, 1, True)
            if size < first:
                total += extensions(rank, size, derived, 1, 1)
            total += extensions(rank, size, derived, 1, int(size > 1))
        return total
    if width == 2 and rank >= 2:
        total = 2 * extensions(rank, 2, derived, 1, 1, True)
        if first >= 2:
            total += extensions(rank, 2, derived, 1, 2, True)
            total += (1 + int(first > 2)) * extensions(rank, 2, derived, 1, 2)
        return total
    return 0


def normalized_rank_five_actions(rank):
    neighbors = rank_five_neighbors()
    return sum(
        prod(max(0, neighbors - 2**j) for j in range(1, size))
        // (gl(size) // (2**size - 1))
        * count * extensions(rank, size, 10, 2, norm_rank, doubling < 5)
        for size in range(3, rank + 1)
        for (doubling, norm_rank), count in rank_five_orbits().items()
        if norm_rank >= (2 if doubling <= 3 else 3)
    )


def normalized_rank_four_actions(rank, width, action_rank):
    neighbors = pivot_neighbors(4, width, action_rank)
    return sum(
        prod(max(0, neighbors - 2**j) for j in range(1, size))
        // (gl(size) // (2**size - 1))
        * count * extensions(rank, size, 4 + width, action_rank, norm_rank, True)
        for size in range((width + action_rank - 1) // action_rank, rank + 1)
        for (doubling, norm_rank), count in orbit_counts(4, min(width, 4 + action_rank), action_rank).items()
        if norm_rank >= minimum_norm_rank(width, doubling, action_rank, size)
    )


@cache
def bound(rank, derived, first):
    width = derived - first
    total = rank_one_actions(rank, derived, first)
    candidates = 1 + (2**width - 1) * (2**first - 1)
    for action_rank in range(2, min(first, width) + 1):
        pivots = gaussian(width, action_rank) * prod(2**first - 2**i
                                                     for i in range(action_rank))
        candidates += pivots
        if first == 4 and width >= 6 and action_rank in (2, 3):
            total += normalized_rank_four_actions(rank, width, action_rank)
            continue
        elif (first, width, action_rank) == (5, 5, 2):
            total += normalized_rank_five_actions(rank)
            continue
        else:
            neighbors = min(candidates, pivot_neighbors(first, width, action_rank))
        minimum_size = (width + action_rank - 1) // action_rank
        for size in range(minimum_size, rank + 1):
            ordered = pivots * prod(max(0, neighbors - 2**i) for i in range(1, size))
            multiplicity = (gl(size) // (2**size - 1)) * 2**max(0, size - action_rank)
            images = min(basis_bound(candidates, size), ordered // multiplicity)
            for squares in range(min(first, width) + 1):
                norm_rank = minimum_norm_rank(width, squares, action_rank, size)
                total += images * extensions(rank, size, derived, action_rank, norm_rank, squares < width)
    return total
