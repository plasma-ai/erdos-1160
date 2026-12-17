"""Bound rank-ten kernels of order 2^19 from Frattini actions."""

from functools import cache
from math import comb, log2
from pathlib import Path

from cohomology_12288 import gaussian, higman_lower, order_three_actions
from elementary_central_burnside import partitions
from mixed_16384 import ROWS
from rank_seven_32768 import unitriangular_rank_counts
from rank_seven_65536 import (basis_bound, negation_neighborhood,
                              rank_one_images, small_deviation_count,
                              index_four_types)

D = 10
W = 9
EXTERIOR = comb(D, 2)
RELATIONS = comb(D + 1, 2)


def subgroups(exponent):
    return sum(gaussian(exponent, rank) for rank in range(min(D, exponent) + 1))


@cache
def involutions(number):
    return sum(basis_bound(number, rank) for rank in range(D + 1))


@cache
def lifts(exponent, image_rank):
    return sum(
        gaussian(exponent, rank) * 2**((exponent-rank)*image_rank)
        for rank in range(min(exponent, D-image_rank) + 1)
    )


@cache
def lifted_involutions(exponent, number):
    return sum(basis_bound(number, rank) * lifts(exponent, rank)
               for rank in range(1, D + 1))


@cache
def lifted_rank_one(exponent, rank, elementary=False):
    return sum(rank_one_images(rank, s, elementary) * lifts(exponent, s)
               for s in range(1, D + 1))


def cohomology(fixed_log, cyclic_log):
    return 2**(EXTERIOR * fixed_log + D * cyclic_log)


def abelian_bound():
    total = 0
    table = Path(__file__).with_name('abelian_involutions_512.txt')
    counts = {
        tuple(map(int, label)): int(number)
        for label, number in map(str.split, table.read_text().splitlines())
    }
    assert set(counts) == set(partitions(W))
    for partition, full in counts.items():
        rank = len(partition)
        cyclic = min(rank, 6-max(0, rank-6))
        low = min(full, small_deviation_count(partition))
        sparse = min(low, negation_neighborhood(rank))
        sparse_bound = cohomology(7, min(rank, 6))
        if rank == 7:
            sparse_bound = max(sparse_bound, 2**(RELATIONS*rank))
        rank_one = sum(rank_one_images(rank, s, rank == W) for s in range(1, D + 1))
        central = gaussian(RELATIONS, W) if rank == W else 2 * 2**(RELATIONS*rank)
        total += (
            central
            + involutions(full) * cohomology(6, cyclic)
            + involutions(low) * cohomology(7, 5)
            + involutions(sparse) * sparse_bound
            + rank_one * cohomology(8, min(rank, 7))
        )
    return total


def small_center(center):
    quotient = W-center
    outer = comb(W, 2)-quotient
    kernel = min(outer, quotient*center+comb(quotient,2)-quotient)
    return (subgroups(kernel)*2**(RELATIONS*center)
            + subgroups(outer)*2**(RELATIONS*(center-1)))


def center_32(elementary):
    if elementary:
        return (
            subgroups(22)*2**(RELATIONS*5)
            + subgroups(32)*cohomology(3,1)
            + lifted_rank_one(22, 5, True)*cohomology(4,3)
        )
    return ((lifts(18,0)+lifts(18,1))*2**(RELATIONS*4)
            + subgroups(28)*cohomology(4,3))


def center_64(elementary):
    if elementary:
        return (
            lifts(18,0)*2**(RELATIONS*6)
            + lifted_involutions(18,1952)*cohomology(4,2)
            + lifted_rank_one(18,6,True)*cohomology(5,4)
        )
    return (
        (lifts(15,0)+lifts(15,1))*2**(RELATIONS*5)
        + lifted_involutions(15,1952)*cohomology(4,2)
        + lifted_involutions(15,min(1952,negation_neighborhood(5)))*cohomology(4,3)
        + lifted_rank_one(15,5)*cohomology(5,4)
    )


def center_128(partition):
    rank = len(partition)
    kernel = 2*rank-1
    if rank == 7:
        return (
            lifts(kernel,0)*2**(RELATIONS*7)
            + lifted_involutions(kernel,28800)*cohomology(4,1)
            + lifted_involutions(kernel,sum(unitriangular_rank_counts(7)[:3]))*cohomology(5,3)
            + lifted_rank_one(kernel,7,True)*cohomology(6,5)
        )
    return (
        (lifts(kernel,0)+lifts(kernel,1))*2**(RELATIONS*rank)
        + lifted_involutions(kernel,28800)*cohomology(5,3)
        + lifted_involutions(kernel,negation_neighborhood(rank))*cohomology(5,4)
        + lifted_rank_one(kernel,rank)*cohomology(6,5)
    )


def nonabelian_bound():
    types = sum(ROWS[511][:2]) - 30
    assert types == 10_494_183
    max_per_type = max(*(small_center(s) for s in range(1,5)),
                       *(center_32(e) for e in (False, True)),
                       *(center_64(e) for e in (False, True)))
    high_centers = sum(index_four_types(p)*center_128(p) for p in partitions(7))
    return types*max_per_type + high_centers


def bound():
    return abelian_bound()+nonabelian_bound()


if __name__ == '__main__':
    weight = 2**D + order_three_actions(D)
    numerator, denominator = higman_lower(13, 8)
    assert abelian_bound() < 2**470
    assert nonabelian_bound() < 2**438
    assert bound()*weight < 2**481
    assert bound()*weight*denominator < numerator
    print('Abelian Frattini exponent', log2(abelian_bound()))
    print('Nonabelian Frattini exponent', log2(nonabelian_bound()))
    print('Rank-ten weighted exponent', log2(bound()*weight))
