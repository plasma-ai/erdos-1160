"""Count class-three kernels using rectangular action differences."""

from functools import cache
from math import comb, log2, prod

from cohomology_12288 import gaussian, gl
from rank_seven_65536 import basis_bound


def pivot_neighbors(source, target, rank):
    """Count candidates when a map and its sum with the pivot have bounded rank."""
    return sum(
        gaussian(target - rank, rank - intersection)
        * gaussian(2 * rank - intersection, rank)
        * gaussian(rank, intersection)
        * 2**((rank - intersection)**2 + source * intersection)
        for intersection in range(max(0, 2 * rank - target), rank + 1)
    )


@cache
def action_counts(generators, source, target):
    counts = {}
    involutions = 1
    for rank in range(1, min(source, target) + 1):
        rank_count = gaussian(target, rank) * prod(2**source - 2**i for i in range(rank))
        involutions += rank_count
        if rank == 1:
            continue
        neighbors = min(involutions, pivot_neighbors(source, target, rank))
        actions = 0
        for size in range(1, generators + 1):
            marked = rank_count * prod(max(0, neighbors - 2**i) for i in range(1, size))
            bases_per_pivot = gl(size) // (2**size - 1)
            pivots_per_image = 2**max(0, size - rank)
            actions += min(
                basis_bound(involutions, size), marked // (bases_per_pivot * pivots_per_image)
            )
        counts[rank] = actions
    return counts


@cache
def bound(generators, derived, first):
    """Bound class-three kernels with elementary abelianization and wide third layer."""
    width = derived - first
    if width < 3:
        raise ValueError('The third layer must have dimension at least three')
    exterior = comb(generators, 2)
    return sum(
        actions * 2**((derived - rank) * exterior + generators * (derived - rank - abs(squares - rank)))
        for rank, actions in action_counts(generators, first, width).items()
        for squares in range(min(first, width) + 1)
    )


if __name__ == '__main__':
    for generators in range(9, 14):
        print(generators, tuple(log2(bound(generators, 10, first)) for first in range(4, 8)))
    if bound(12, 10, 4) >= 2**688:
        raise AssertionError('The rank-twelve class-three seed exceeded its ceiling')
