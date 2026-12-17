"""Bound rank-eight groups of order 262144 with Frattini centers of order 128 or 256."""

from collections import Counter
from functools import cache
from math import comb, log2, prod

from cohomology_12288 import gaussian, order_three_actions
from elementary_central_burnside import partitions
from mixed_16384 import ROWS
from rank_seven_16384 import ABELIAN_INVOLUTIONS
from rank_seven_32768 import INVOLUTIONS, unitriangular_rank_counts
from rank_seven_65536 import basis_bound, negation_neighborhood, rank_one_images

RANK = 8
EXTERIOR = comb(RANK, 2)
RELATIONS = comb(RANK + 1, 2)


@cache
def lift_bound(kernel_exponent, image_rank):
    return sum(
        gaussian(kernel_exponent, rank) * 2**((kernel_exponent - rank) * image_rank)
        for rank in range(1 + min(kernel_exponent, RANK - image_rank))
    )


def lifted_involution_bound(kernel_exponent, number):
    return sum(
        basis_bound(number, rank) * lift_bound(kernel_exponent, rank)
        for rank in range(1, RANK + 1)
    )


def lifted_rank_one_bound(kernel_exponent, center_rank, elementary):
    return sum(
        rank_one_images(center_rank, rank, elementary) * lift_bound(kernel_exponent, rank)
        for rank in range(1, RANK + 1)
    )


def elementary_quotient_types(partition, quotient_rank):
    parameters = comb(quotient_rank + 1, 2)
    return prod(
        sum(gaussian(parameters, rank) for rank in range(1 + min(parameters, multiplicity)))
        for multiplicity in Counter(partition).values()
    )


def cohomology(fixed, cyclic):
    return 2**(EXTERIOR * fixed + RANK * cyclic)


def bound_center_256():
    rank_counts = unitriangular_rank_counts(8)
    total = 0
    for partition in partitions(8):
        center_rank = len(partition)
        kernel = 2 * center_rank - 1
        if center_rank >= 7:
            all_involutions, small_involutions = sum(rank_counts), sum(rank_counts[:3])
        else:
            all_involutions, small_involutions = INVOLUTIONS[''.join(map(str, partition))]

        def cohomology_from_minus(minus):
            fixed = 8 - minus
            plus = max(0, minus - (8 - center_rank))
            return cohomology(fixed, min(center_rank, fixed - plus))

        per_type = (
            lift_bound(kernel, 0) * 2**(RELATIONS * center_rank)
            + lifted_rank_one_bound(kernel, center_rank, center_rank == 8) * cohomology_from_minus(1)
            + lifted_involution_bound(kernel, small_involutions) * cohomology_from_minus(2)
            + lifted_involution_bound(kernel, all_involutions) * cohomology_from_minus(3)
        )
        total += elementary_quotient_types(partition, 2) * per_type
    return total


def bound_center_128():
    counts = dict(ABELIAN_INVOLUTIONS)
    small_elementary = sum(unitriangular_rank_counts(7)[:3])
    assert small_elementary == 9208
    elementary_quotient = 0
    nonabelian_quotient_max = 0
    for partition in partitions(7):
        center_rank = len(partition)
        all_involutions = counts[''.join(map(str, partition))]
        elementary_center = center_rank == 7

        def per_type(kernel):
            rank_one = lifted_rank_one_bound(kernel, center_rank, elementary_center)
            total_images = lifted_involution_bound(kernel, all_involutions)
            central = lift_bound(kernel, 0) * 2**(RELATIONS * center_rank)
            if elementary_center:
                return (
                    central + rank_one * cohomology(6, 5)
                    + lifted_involution_bound(kernel, small_elementary) * cohomology(5, 3)
                    + total_images * cohomology(4, 1)
                )
            central += lift_bound(kernel, 1) * 2**(RELATIONS * center_rank)
            sparse_involutions = min(all_involutions, negation_neighborhood(center_rank))
            return (
                central + rank_one * cohomology(6, min(center_rank, 5))
                + lifted_involution_bound(kernel, sparse_involutions) * cohomology(5, 5)
                + total_images * cohomology(5, 3)
            )

        elementary_quotient += (
            elementary_quotient_types(partition, 3) * per_type(3 * center_rank - 1)
        )
        nonabelian_quotient_max = max(nonabelian_quotient_max, per_type(2 * center_rank))

    kernel_types = sum(ROWS[1023][:2])
    assert kernel_types == 49_487_367_289
    return elementary_quotient + kernel_types * nonabelian_quotient_max


def bound():
    return bound_center_128() + bound_center_256()


if __name__ == '__main__':
    center128 = bound_center_128()
    center256 = bound_center_256()
    total = center128 + center256
    weight = 2**RANK + order_three_actions(RANK)
    assert weight == 499
    assert total < 2**405
    for label, value in (
        ('Center 128', center128),
        ('Center 256', center256),
        ('Total', total),
        ('Weighted total', total * weight),
    ):
        print(label, value, log2(value))
