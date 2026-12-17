"""Use correlated central lifts to bound rank ten at order 2^22."""

from functools import cache
from math import comb, log2, prod
from unittest.mock import patch

import rank_nine_524288
from abelian_262144 import profile_bound, read_involution_counts, read_profile_counts
from cohomology_12288 import abelian_count, gaussian, order_three_actions
from rank_nine_abelian_seed import general_bound
from rank_seven_65536 import basis_bound
from rank_six_65536 import profiles
from ranks_seven_eight_1048576 import extension_exponent as near_elementary_exponent
from s3_rank_three import extension_exponent as elementary_pencil_exponent


D = 10
EXCEPTION = (10, 3, 4)


@cache
def abelian_seeds(rank):
    profiles_by_type = read_profile_counts()
    counts = {}
    for partition, full in read_involution_counts().items():
        if partition in profiles_by_type:
            counts[partition] = profile_bound(partition, profiles_by_type[partition], rank)
        else:
            counts[partition] = general_bound(partition, full, rank)
    relations = comb(rank + 1, 2)
    counts[(1,) * 10] += gaussian(relations, 10) - 2**(10 * relations)
    return counts


@cache
def frattini_order_1024(rank):
    rank_nine_524288.branch_bounds.cache_clear()
    try:
        with patch.object(rank_nine_524288, 'RANK', rank):
            other = sum(value for name, value in rank_nine_524288.branch_bounds().items()
                        if name != 'Abelian Frattini subgroup')
    finally:
        rank_nine_524288.branch_bounds.cache_clear()
    return sum(abelian_seeds(rank).values()) + other


def extension_exponent(n, rank, derived, group_class, first):
    return min(near_elementary_exponent(n, rank, derived, group_class, first),
               elementary_pencil_exponent(n, rank, derived, group_class, first))


@cache
def lift_exponents():
    ordinary = []
    exceptional = []
    for derived in range(11):
        for group_class, first in profiles(20, D, derived):
            cost = extension_exponent(20, D, derived, group_class, first)
            terms = (
                cost + extension_exponent(21, D, derived + 1, next_class, next_first)
                for next_class, next_first in profiles(21, D, derived + 1)
                if group_class <= next_class <= group_class + 1
                and first <= next_first <= first + (next_class == 2)
            )
            bucket = exceptional if (derived, group_class, first) == EXCEPTION else ordinary
            bucket.extend(terms)
    return max(ordinary), max(exceptional)


@cache
def exceptional_seed():
    # The elementary Frattini action differences map C2^4 into gamma_3=C2^6.
    total = 0
    involutions = 1
    for rank in range(1, 5):
        involutions += gaussian(6, rank) * prod(2**4 - 2**i for i in range(rank))
        actions = sum(basis_bound(involutions, s) for s in range(1, D + 1))
        exponent = comb(D, 2) * (10 - rank) + D * (10 - 2 * rank)
        total += actions * 2**exponent
    return total + sum(count for partition, count in abelian_seeds(D).items()
                       if max(partition) == 2)


@cache
def bound():
    ordinary, exceptional = lift_exponents()
    if (ordinary, exceptional) != (225, 233):
        raise AssertionError('The correlated lift costs differ from the stated exponents')
    value = frattini_order_1024(D) * 2**ordinary + exceptional_seed() * 2**exceptional
    value += abelian_count(21, D) * 2**comb(D + 1, 2) + abelian_count(22, D)
    return value


if __name__ == '__main__':
    upper = bound() * (2**D + order_three_actions(D))
    if upper >= 2**767:
        raise AssertionError('The weighted rank-ten estimate exceeded its bound')
    print('Seed upper exponent', log2(frattini_order_1024(D)))
    print('Exceptional seed upper exponent', log2(exceptional_seed()))
    print('Weighted rank ten upper bound', upper, log2(upper))
