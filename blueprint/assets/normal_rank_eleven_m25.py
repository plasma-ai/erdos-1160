"""Exact central-lift bounds for ranks eleven and twelve at order 2^23."""

from functools import cache
from math import comb, log2, prod

from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from rank_seven_32768 import unitriangular_rank_counts
from rank_seven_65536 import basis_bound
from rank_six_65536 import profiles
from rank_ten_4194304 import abelian_seeds, extension_exponent, frattini_order_1024


D = 11
SEED = D + 10
TARGET = 23
REFINED_SEED = (21, 10, 3, 4)
DIRECT_SEEDS = ((21, 9, 3, 3), (22, 11, 3, 4))
SEPARATED = frozenset((*DIRECT_SEEDS, REFINED_SEED))


@cache
def improved_seed(rank=D):
    """Replace the rank-one elementary Frattini actions by conjugacy types."""
    count = frattini_order_1024(rank)
    involutions = 1 + unitriangular_rank_counts(10)[1]
    exponent = comb(rank, 2) * 9 + 8 * rank
    discarded = sum(basis_bound(involutions, action_rank) for action_rank in range(1, rank + 1))
    return count + (18 - discarded) * 2**exponent


@cache
def exceptional_seed():
    """Upper bound for elementary abelianization and derived rank four."""
    count = sum(value for p, value in abelian_seeds(D).items() if max(p) == 2)
    involutions = 1
    for rank in range(1, 5):
        involutions += gaussian(6, rank) * prod(2**4-2**j for j in range(rank))
        action_count = sum(basis_bound(involutions, s) for s in range(1, D + 1))
        exponent = comb(D, 2) * (10 - rank) + D * (10 - 2 * rank)
        count += action_count * 2**exponent
    return count


def direct_seed(n, derived, group_class, first):
    if group_class != 3 or n - D - derived not in (0, 1):
        raise AssertionError('The direct count needs elementary lower central layers')
    slack = n - D - derived
    square_commutator_dimension = comb(D + 1, 2)
    next_dimension = extension_exponent(D + slack + first, D, first, 2, first)
    return gaussian(square_commutator_dimension, first) * gaussian(next_dimension, derived - first)


@cache
def lift_cost(n, derived, group_class, first):
    if n == TARGET:
        return 0
    tails = [
        lift_cost(n + 1, derived + 1, next_class, next_first)
        for next_class, next_first in profiles(n + 1, D, derived + 1)
        if group_class <= next_class <= group_class + 1
        and first <= next_first <= first + (next_class == 2)
        and (n + 1, derived + 1, next_class, next_first) not in SEPARATED
    ]
    tail = max(tails, default=-1)
    return extension_exponent(n, D, derived, group_class, first) + tail if tail >= 0 else -1


def descendants(seed_count, profile):
    exponent = lift_cost(*profile)
    return seed_count * 2**exponent if exponent >= 0 else 0


@cache
def branch_bounds():
    ordinary_cost = max(
        lift_cost(SEED, derived, group_class, first)
        for derived in range(SEED - D + 1)
        for group_class, first in profiles(SEED, D, derived)
        if (SEED, derived, group_class, first) not in SEPARATED
    )
    return (
        improved_seed() * 2**ordinary_cost,
        descendants(exceptional_seed(), REFINED_SEED),
        *(descendants(direct_seed(*profile), profile) for profile in DIRECT_SEEDS),
        sum(descendants(abelian_count(n, D), (n, 0, 1, 0)) for n in range(SEED + 1, TARGET + 1)),
    )


def bound():
    return sum(branch_bounds()) * (2**D + order_three_actions(D))


def rank_twelve_bound():
    rank = 12
    cost = max(
        extension_exponent(22, rank, derived, group_class, first)
        for derived in range(11)
        for group_class, first in profiles(22, rank, derived)
    )
    count = improved_seed(rank) * 2**cost + abelian_count(23, rank)
    return count * (2**rank + order_three_actions(rank))


if __name__ == '__main__':
    total = bound()
    numerator, denominator = higman_lower(16, 9)
    print('Improved rank-eleven seed exponent', log2(improved_seed()))
    print('Branch exponents before Sylow weight', [log2(x) if x else None for x in branch_bounds()])
    print('Weighted rank-eleven exponent', log2(total))
    if 16 * total * denominator >= numerator:
        raise AssertionError('The rank-eleven count exceeded one sixteenth of the comparison')
    total_twelve = rank_twelve_bound()
    print('Weighted rank-twelve exponent', log2(total_twelve))
    if 2**18 * total_twelve * denominator >= numerator:
        raise AssertionError('The rank-twelve count exceeded its comparison allowance')
