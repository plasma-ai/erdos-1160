"""Bound rank-eight groups of order 262144 with small nonabelian Frattini centers."""

from math import comb, log2

from cohomology_12288 import gaussian
from mixed_16384 import ROWS
from rank_seven_32768 import unitriangular_rank_counts
from rank_seven_65536 import negation_neighborhood
from rank8_high_centers import (
    RELATIONS,
    cohomology,
    lift_bound,
    lifted_involution_bound,
    lifted_rank_one_bound,
)


def per_type_bound(exponent, rank):
    quotient = 10 - exponent
    kernel = min(45 - quotient, quotient * rank + comb(quotient, 2) - quotient)
    trivial_action = lift_bound(kernel, 0) * 2**(RELATIONS * rank)

    if exponent == rank:
        total = trivial_action
        if rank >= 2:
            total += lifted_rank_one_bound(kernel, rank, True) * cohomology(rank - 1, rank - 2)
        counts = unitriangular_rank_counts(rank)
        for deviation_rank in range(2, rank // 2 + 1):
            total += lifted_involution_bound(kernel, sum(counts[:deviation_rank + 1])) * cohomology(
                rank - deviation_rank, rank - 2 * deviation_rank
            )
        return total

    total = trivial_action + lift_bound(kernel, 1) * 2**(RELATIONS * rank)
    total += lifted_rank_one_bound(kernel, rank, False) * cohomology(
        exponent - 1, min(rank, exponent - 2)
    )
    involutions = min(1952, 2**(rank * (exponent - rank) + comb(rank, 2)))
    if exponent >= 4:
        total += lifted_involution_bound(kernel, involutions) * cohomology(exponent - 2, exponent - 4)
    if exponent >= 3:
        sparse = min(involutions, negation_neighborhood(rank))
        extension_bound = cohomology(exponent - 2, min(rank, exponent - 3))
        if rank <= exponent - 2:
            extension_bound = max(extension_bound, 2**(RELATIONS * rank))
        total += lifted_involution_bound(kernel, sparse) * extension_bound
    return total


def elementary_64_types():
    quotient_types = sum(ROWS[15][:2])
    assert quotient_types == 14
    return quotient_types * sum(gaussian(10, rank) for rank in range(7))


def bound():
    types = sum(ROWS[1023][:2]) - 42
    assert types == 49_487_367_247
    other_center = max(
        per_type_bound(exponent, rank)
        for exponent in range(1, 7)
        for rank in range(1, exponent + 1)
        if (exponent, rank) != (6, 6)
    )
    return types * other_center + elementary_64_types() * per_type_bound(6, 6)


if __name__ == '__main__':
    for exponent in range(1, 7):
        largest = max(per_type_bound(exponent, rank) for rank in range(1, exponent + 1))
        print(exponent, log2(largest))
    result = bound()
    assert result * 499 < 2**406
    print('Small-center bound', result, log2(result))
    print('Weighted small-center bound', result * 499, log2(result * 499))
