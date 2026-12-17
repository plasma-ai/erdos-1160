"""Bound the rank-seven contribution with a center of order 128 in the kernel."""

from collections import Counter
from math import log2, prod

from cohomology_12288 import gaussian
from elementary_central_burnside import partitions
from mixed_16384 import ROWS
from rank_seven_16384 import ABELIAN_INVOLUTIONS
from rank_seven_32768 import unitriangular_rank_counts
from rank_seven_65536 import (
    lift_bound,
    lifted_involution_bound,
    lifted_rank_one_bound,
    negation_neighborhood,
)


def elementary_quotient_types(partition):
    """Count the orbits of the six square and commutator parameters."""
    return prod(
        sum(gaussian(6, rank) for rank in range(1 + min(6, multiplicity)))
        for multiplicity in Counter(partition).values()
    )


def extension_bound(partition, restriction_exponent, involutions):
    """Bound marked extensions over a fixed order-1024 kernel."""
    rank = len(partition)
    if rank == 7:
        small_involutions = sum(unitriangular_rank_counts(7)[:3])
        assert small_involutions == 9208
        return (
            lift_bound(restriction_exponent, 0) * 2**196
            + lifted_involution_bound(restriction_exponent, involutions) * 2**91
            + lifted_involution_bound(restriction_exponent, small_involutions) * 2**126
            + lifted_rank_one_bound(restriction_exponent, 7, True) * 2**161
        )

    small_involutions = min(involutions, negation_neighborhood(rank))
    return (
        (lift_bound(restriction_exponent, 0) + lift_bound(restriction_exponent, 1))
        * 2**(28 * rank)
        + lifted_involution_bound(restriction_exponent, involutions) * 2**126
        + lifted_involution_bound(restriction_exponent, small_involutions) * 2**140
        + lifted_rank_one_bound(restriction_exponent, rank) * 2**(126 + 7 * rank)
    )


def bounds():
    involutions = dict(ABELIAN_INVOLUTIONS)
    abelian_quotient = 0
    max_nonabelian_quotient = 0
    for partition in partitions(7):
        rank = len(partition)
        center_involutions = involutions[''.join(map(str, partition))]
        abelian_quotient += (
            elementary_quotient_types(partition)
            * extension_bound(partition, 3 * rank - 1, center_involutions)
        )
        max_nonabelian_quotient = max(
            max_nonabelian_quotient,
            extension_bound(partition, 2 * rank, center_involutions),
        )
    kernel_types = sum(ROWS[1023][:2])
    assert kernel_types == 49_487_367_289
    return abelian_quotient, kernel_types * max_nonabelian_quotient


def bound():
    return sum(bounds())


if __name__ == '__main__':
    abelian_quotient, nonabelian_quotient = bounds()
    print('Elementary central quotient', abelian_quotient, log2(abelian_quotient))
    print('Nonabelian central quotient', nonabelian_quotient, log2(nonabelian_quotient))
    result = abelian_quotient + nonabelian_quotient
    assert result < 2**323
    print('Rank-seven center-128 contribution', result, log2(result))
