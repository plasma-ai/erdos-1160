"""Refine the abelian Frattini subgroup seed for the rank-nine recurrence."""

from functools import cache
from math import comb, log2
from unittest.mock import patch

import rank_nine_2097152 as recurrence
from abelian_262144 import (
    involution_bound, profile_bound, read_involution_counts, read_profile_counts,
)
from rank_nine_524288 import branch_bounds as original_branches
from rank_seven_65536 import negation_neighborhood, rank_one_images, small_deviation_count
from ranks_seven_eight_1048576 import higman_parameters


def general_bound(partition, full, d):
    exterior = comb(d, 2)
    relations = comb(d + 1, 2)
    rank = len(partition)
    has_high_negation = rank <= 7
    low = min(full, small_deviation_count(partition) + has_high_negation)
    sparse = min(low, negation_neighborhood(rank))
    high_exponent = min(rank, 7) * exterior + d * min(rank, 7 - max(1, rank - 7))
    low_exponent = min(rank, 8) * exterior + d * min(rank, 6)
    sparse_exponent = min(rank, 8) * exterior + d * min(rank, 7)
    if rank == 8:
        sparse_exponent = max(sparse_exponent, relations * rank)
    rank_one_exponent = min(rank, 9) * exterior + d * min(rank, 8)
    rank_one = sum(rank_one_images(rank, s, rank == 10) for s in range(1, d + 1))
    return (
        2 * 2**(relations * rank)
        + involution_bound(full, d) * 2**high_exponent
        + involution_bound(low, d) * 2**low_exponent
        + involution_bound(sparse, d) * 2**sparse_exponent
        + rank_one * 2**rank_one_exponent
    )


@cache
def abelian_bound(d):
    profiles = read_profile_counts()
    return sum(
        profile_bound(partition, profiles[partition], d)
        if partition in profiles else general_bound(partition, full, d)
        for partition, full in read_involution_counts().items()
    )


@cache
def refined_branches():
    return {**original_branches(), 'Abelian Frattini subgroup': abelian_bound(9)}


@cache
def bound(n):
    recurrence.class_three_count.cache_clear()
    recurrence.branch_counts.cache_clear()
    try:
        with patch.object(recurrence, 'branch_bounds', refined_branches):
            return recurrence.bound(n)
    finally:
        recurrence.class_three_count.cache_clear()
        recurrence.branch_counts.cache_clear()


if __name__ == '__main__':
    print('Refined abelian seed exponent', log2(abelian_bound(9)))
    for m in range(23, 30):
        weighted = bound(m - 2) * 755
        numerator, denominator = higman_parameters(m)
        multiplier = 1 if m == 26 else 8
        if multiplier * weighted * denominator >= numerator:
            raise AssertionError(f'The weighted rank-nine estimate exceeded its bound at m={m}')
        print('m', m, 'weighted exponent', log2(weighted))
