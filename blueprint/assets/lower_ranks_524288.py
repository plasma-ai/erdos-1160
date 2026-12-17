"""Bound the rank-seven and rank-eight groups of order 2^19."""

from functools import cache
from math import log2

from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from radical_tensor_32768 import extension_exponent
from rank_eight_262144 import bound as rank_eight_at_262144
from rank_seven_262144 import (
    ROWS, abelian_frattini, center_128, center_256, partitions, per_type_bound,
)
from rank_six_65536 import profiles


@cache
def rank_seven_exponents():
    ordinary = []
    special = []
    d = 7
    for k in range(11):
        for group_class, first in profiles(17, d, k):
            initial = extension_exponent(17, d, k, group_class, first)
            exponents = (
                initial + extension_exponent(18, d, k + 1, next_class, next_first)
                for next_class, next_first in profiles(18, d, k + 1)
                if group_class <= next_class <= group_class + 1
                and first <= next_first <= first + (next_class == 2)
            )
            if k == 10 and (group_class <= 3 or (group_class, first) == (4, 2)):
                special.extend(exponents)
            else:
                ordinary.extend(exponents)
    return max(ordinary), max(special)


@cache
def rank_seven_bound():
    d = 7
    elementary_center = (1,) * 6
    small_centers = [
        per_type_bound(partition)
        for size in range(1, 7) for partition in partitions(size)
        if partition != elementary_center
    ]
    group_types = sum(ROWS[1023][:2]) - 42
    ordinary = group_types * max(small_centers)

    dim = max(
        extension_exponent(4, rank, k, group_class, first)
        for rank in range(1, 4) for k in range(5 - rank)
        for group_class, first in profiles(4, rank, k)
    )
    assert dim == 7
    other_quotients = sum(ROWS[15][:2]) - 1
    assert other_quotients == 13
    elementary_center_types = sum(
        gaussian(10, rank) + other_quotients * gaussian(dim, rank)
        for rank in range(7)
    )
    ordinary += elementary_center_types * per_type_bound(elementary_center)
    ordinary += center_128()

    special = abelian_frattini(d) + center_256()
    ordinary_exponent, special_exponent = rank_seven_exponents()
    assert (ordinary_exponent, special_exponent) == (146, 150)
    return (
        (ordinary + special) * 2**ordinary_exponent
        + special * 2**special_exponent
        + abelian_count(18, d) * 2**28
        + abelian_count(19, d)
    )


@cache
def rank_eight_bound():
    d = 8
    exponent = max(
        extension_exponent(18, d, k, group_class, first)
        for k in range(11) for group_class, first in profiles(18, d, k)
    )
    assert exponent == 86
    return rank_eight_at_262144() * 2**exponent


def bounds():
    return {7: rank_seven_bound(), 8: rank_eight_bound()}


if __name__ == '__main__':
    weighted = 0
    for rank, count in bounds().items():
        contribution = count * (2**rank + order_three_actions(rank))
        assert contribution < 2**494
        print('Rank', rank, 'weighted bound', contribution, log2(contribution))
        weighted += contribution
    numerator, denominator = higman_lower(13, 8)
    assert weighted < 2**495
    assert weighted * denominator < numerator
    print('Combined weighted bound', weighted, log2(weighted))
