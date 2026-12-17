"""Sharpen the higher-class Frattini seed counts at order 2^(rank+10)."""

from functools import cache
from math import comb, log2

from abelian_262144 import profile_bound
from normal_rank_thirteen_m26 import exponent_eight_profiles
from rank_four_class_four_m26 import branch_bounds, elementary_bound
from rank_seven_32768 import unitriangular_rank_counts
from rank_seven_65536 import basis_bound
from rank_ten_4194304 import abelian_seeds


@cache
def non_elementary_bound(rank):
    _, cyclic_four, other_abelian, nonabelian = branch_bounds(rank, 4)
    original = abelian_seeds(rank)
    for partition, involutions in exponent_eight_profiles().items():
        other_abelian += min(0, profile_bound(partition, involutions, rank) - original[partition])
    return cyclic_four + other_abelian + nonabelian


@cache
def bound(rank=13, first=4):
    return elementary_bound(rank, first) + non_elementary_bound(rank)


@cache
def class_five_bound(rank=13):
    involutions = unitriangular_rank_counts(10)
    elementary = 0
    for action_rank in (4, 5):
        cumulative = sum(involutions[:action_rank + 1])
        actions = sum(basis_bound(cumulative, size) for size in range(1, rank + 1))
        exponent = (10 - action_rank) * comb(rank, 2) + rank * (10 - 2 * action_rank)
        elementary += actions * 2**exponent
    return elementary + non_elementary_bound(rank)


if __name__ == '__main__':
    for first in (4, 5):
        total = bound(first=first)
        if total >= 2**795:
            raise AssertionError('The rank-thirteen class-four seed exceeded its comparison allowance')
        print('First commutator rank', first, 'seed exponent', log2(total))
    total = class_five_bound()
    if total >= 2**794:
        raise AssertionError('The rank-thirteen class-five seed exceeded its comparison allowance')
    print('Class at least five seed exponent', log2(total))
