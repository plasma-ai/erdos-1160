"""Bound the rank-thirteen normal-Sylow contribution at order 3*2^24."""

from collections import defaultdict
from functools import cache
from math import comb, log2, prod
from pathlib import Path

from abelian_262144 import involution_bound, profile_bound, read_involution_counts
from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from normal_rank_eleven_m25 import improved_seed
from normal_rank_ten_m25 import extension_exponent
from rank_seven_32768 import unitriangular_rank_counts
from rank_seven_65536 import basis_bound
from rank_six_65536 import profiles
from rank_ten_4194304 import abelian_seeds


D = 13
SEED = 23
EXCEPTION = (10, 3, 4)


def cyclic_four_correction(rank):
    """Replace subgroup counts for the action on C4 times C2^8 fixing all involutions."""
    exponent = 9 * comb(rank, 2) + 8 * rank
    return (19 - involution_bound(512, rank)) * 2**exponent


def elementary_rank_two_correction(rank):
    """Normalize a rank-two involution and count the possible basis completions."""
    admissible = 3 * 2**15 + 2**17 + 63 * 6 * 5 * 2**7
    action_types = sum(
        admissible**(size - 1) // prod(2**size - 2**j for j in range(1, size))
        for size in range(1, rank + 1)
    )
    old_counts = sum(unitriangular_rank_counts(10)[:3])
    exponent = 8 * comb(rank, 2) + 6 * rank
    return (action_types + 1 - involution_bound(old_counts, rank)) * 2**exponent


@cache
def exponent_eight_profiles():
    counts = defaultdict(dict)
    types = {7: (1,) * 7 + (3,), 5: (1,) * 5 + (2, 3)}
    path = Path(__file__).with_name('order_eight_frattini_profiles.txt')
    for line in path.read_text().splitlines():
        low, fixed, minus, plus, count = map(int, line.split())
        profile = fixed, minus, plus
        partition = types[low]
        if count <= 0 or profile in counts[partition]:
            raise AssertionError('Invalid exponent-eight profile table')
        counts[partition][profile] = count
    involutions = read_involution_counts()
    for partition in types.values():
        if sum(counts[partition].values()) != involutions[partition]:
            raise AssertionError('The exponent-eight profile table has the wrong total')
    return counts


@cache
def refined_seed(rank):
    """Count rank-d groups with Frattini subgroup of order 1024."""
    order_eight = sum(
        min(0, profile_bound(partition, counts, rank) - abelian_seeds(rank)[partition])
        for partition, counts in exponent_eight_profiles().items()
    )
    return (improved_seed(rank) + cyclic_four_correction(rank)
            + elementary_rank_two_correction(rank) + order_eight)


@cache
def exceptional_seed():
    """Count the class-three seed with elementary abelianization."""
    total = sum(count for partition, count in abelian_seeds(D).items()
                if max(partition) == 2)
    total += cyclic_four_correction(D)
    involutions = 1
    for rank in range(1, 5):
        involutions += gaussian(6, rank) * prod(2**4 - 2**j for j in range(rank))
        actions = 18 if rank == 1 else sum(basis_bound(involutions, action_rank)
                                          for action_rank in range(1, D + 1))
        exponent = comb(D, 2) * (10 - rank) + D * (10 - 2 * rank)
        total += actions * 2**exponent
    return total


@cache
def branch_bounds():
    ordinary_cost = max(
        extension_exponent(SEED, D, derived, group_class, first)
        for derived in range(SEED - D + 1)
        for group_class, first in profiles(SEED, D, derived)
        if (derived, group_class, first) != EXCEPTION
    )
    exceptional_cost = extension_exponent(SEED, D, *EXCEPTION)
    return (refined_seed(D) * 2**ordinary_cost,
            exceptional_seed() * 2**exceptional_cost,
            abelian_count(SEED + 1, D))


def bound():
    return sum(branch_bounds()) * (2**D + order_three_actions(D))


if __name__ == '__main__':
    total = bound()
    numerator, denominator = higman_lower(17, 9)
    if 512 * total * denominator >= numerator:
        raise AssertionError('The rank-thirteen subtotal exceeded its comparison allowance')
    print('Branch exponents before Sylow weight', [log2(value) for value in branch_bounds()])
    print('Weighted rank-thirteen exponent', log2(total))
