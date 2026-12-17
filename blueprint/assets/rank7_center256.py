"""Bound rank-seven kernels of order 131072 whose Frattini subgroup has center of order 256."""

from math import log2

from elementary_central_burnside import partitions
from rank_seven_32768 import INVOLUTIONS, unitriangular_rank_counts
from rank_seven_65536 import (
    index_four_types,
    lift_bound,
    lifted_involution_bound,
    lifted_rank_one_bound,
)


def cohomology_exponent(rank, minus_image):
    fixed = 8 - minus_image
    plus_image = max(0, minus_image - (8 - rank))
    return 21 * fixed + 7 * min(rank, fixed - plus_image)


def bound():
    total = 0
    rank_counts = unitriangular_rank_counts(8)
    for center in partitions(8):
        rank = len(center)
        lift_exponent = 2 * rank - 1
        if rank >= 7:
            all_involutions = sum(rank_counts)
            small_involutions = sum(rank_counts[:3])
        else:
            all_involutions, small_involutions = INVOLUTIONS["".join(map(str, center))]

        identity = lift_bound(lift_exponent, 0) * 2**(28 * rank)
        rank_one = lifted_rank_one_bound(lift_exponent, rank, rank == 8)
        small = lifted_involution_bound(lift_exponent, small_involutions)
        large = lifted_involution_bound(lift_exponent, all_involutions)
        per_type = (
            identity
            + rank_one * 2**cohomology_exponent(rank, 1)
            + small * 2**cohomology_exponent(rank, 2)
            + large * 2**cohomology_exponent(rank, 3)
        )
        total += index_four_types(center) * per_type
    return total


if __name__ == "__main__":
    result = bound()
    assert 0 < result < 2**327
    print("Rank seven, center of order 256:", result)
    print("Base-two logarithm:", log2(result))
