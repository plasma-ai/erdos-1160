"""Count class-four seeds whose derived group of order 1024 is nonabelian."""

from functools import cache
from math import comb, log2

from cohomology_12288 import gaussian
from elementary_central_burnside import partitions
from rank8_high_centers import elementary_quotient_types
from rank_seven_32768 import INVOLUTIONS, unitriangular_rank_counts
from rank_seven_65536 import basis_bound, rank_one_images


def center_involutions(partition):
    missing = 8 - sum(partition)
    embedded = (1,) * missing + partition
    if len(embedded) >= 7:
        elementary = unitriangular_rank_counts(8)
        return sum(elementary), sum(elementary[:3])
    return INVOLUTIONS[''.join(map(str, embedded))]


def outer_lifts(generators, kernel, projected):
    return sum(
        gaussian(kernel, rank) * 2**((kernel - rank) * projected)
        for rank in range(min(kernel, generators - projected) + 1)
    )


def cohomology_exponent(generators, exponent, rank, deviation):
    fixed = exponent - deviation
    norm = max(0, deviation - (exponent - rank))
    return comb(generators, 2) * fixed + generators * min(rank, fixed - norm)


def per_center(generators, partition):
    exponent, rank = sum(partition), len(partition)
    quotient = 10 - exponent
    kernel = quotient * (rank - 1)
    full, small = center_involutions(partition)
    size_cap = 2**(rank * (exponent - rank) + comb(rank, 2))
    full, small = min(full, size_cap), min(small, size_cap)
    total = 0
    for projected in range(1, generators + 1):
        choices = (
            rank_one_images(rank, projected, rank == exponent),
            basis_bound(small, projected),
            basis_bound(full, projected),
        )
        actions = sum(
            number * 2**cohomology_exponent(generators, exponent, rank, deviation)
            for deviation, number in enumerate(choices, start=1)
        )
        total += actions * outer_lifts(generators, kernel, projected)
    return elementary_quotient_types(partition, quotient) * total


@cache
def bound(generators):
    return sum(
        per_center(generators, partition)
        for exponent in range(6, 9)
        for partition in partitions(exponent)
    )


if __name__ == '__main__':
    for rank in (10, 11, 12, 13, 14):
        print('Rank and nonabelian Frattini seed exponent', rank, log2(bound(rank)))
