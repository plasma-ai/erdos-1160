"""Count class-four seeds using fixed-action orbits and nontrivial torsion action."""

from collections import Counter
from functools import cache
from math import comb, prod

from abelian_262144 import profile_bound, read_profile_counts
from class_four_seed_m28 import trivial_center_256
from class_three_action_orbits_m30 import extensions
from elementary_central_burnside import partitions
from nonabelian_class_four_m28 import bound as nonabelian_bound
from nonabelian_class_four_m28 import per_center
from normal_rank_thirteen_m26 import exponent_eight_profiles
from rank_four_class_four_m26 import square_zero_maps
from rank_seven_32768 import unitriangular_rank_counts
from rank_seven_65536 import basis_bound
from rank_ten_4194304 import abelian_seeds, frattini_order_1024


@cache
def small_action(generators, first):
    extra_image = 7 - first
    if extra_image < 0:
        return 0
    compatible_flags = (2**7 - 1) + (2**7 - 2) * (2**6 - 1)
    doubling_in_last_layer = 2**7 - 1
    return sum(
        (2**(9 + extra_image))**(size - 2) // prod(2**size - 2**j for j in range(2, size))
        * ((1 + compatible_flags - doubling_in_last_layer) * extensions(generators, size, 10, 2, 2, True)
           + doubling_in_last_layer * extensions(generators, size, 10, 2, 2))
        for size in range(2, generators + 1)
    )


@cache
def large_action(generators, first, cyclic_four):
    total = 0
    for layer in range(1, 10 - first):
        cumulative = sum(square_zero_maps(layer, rank, first) for rank in range(3))
        for rank in range(3, 6):
            cumulative += square_zero_maps(layer, rank, first)
            total += (1 + cyclic_four) * sum(
                basis_bound(cumulative, size)
                * extensions(generators, size, 10, rank, rank - cyclic_four, layer > cyclic_four)
                for size in range(1, generators + 1)
            )
    return total


@cache
def nontrivial_torsion_action(partition, rank, fixed_cap=None):
    profiles = read_profile_counts().get(partition) or exponent_eight_profiles()[partition]
    if fixed_cap is None:
        fixed_cap = len(partition) - 1
    exterior = comb(rank, 2)
    exponents = Counter()
    ceiling = 0
    for (fixed, minus, plus), count in profiles.items():
        if not minus:
            continue
        exponent = exterior * fixed + rank * (10 - minus - plus)
        exponents[exponent] += count
        if fixed <= fixed_cap:
            ceiling = max(ceiling, exponent)
    cumulative = 1
    total = 0
    for exponent, count in sorted(exponents.items(), reverse=True):
        cumulative += count
        if exponent <= ceiling:
            total += sum(
                basis_bound(cumulative, size) * ((rank - size) // 2 + 1)
                * 2**(exponent - comb(rank - size, 2))
                for size in range(1, rank + 1)
            )
    return total


def single_order_eight(rank):
    partition = (1,) * 7 + (3,)
    moving_torsion = nontrivial_torsion_action(partition, rank)
    inversion = extensions(rank, 1, 10, 2, 0, True)
    other = 200 * sum(extensions(rank, size, 10, 2, 1, True)
                      for size in range(1, min(9, rank) + 1))
    return moving_torsion + inversion + other


@cache
def bound(rank, first):
    abelian = abelian_seeds(rank)
    nonabelian = frattini_order_1024(rank) - sum(abelian.values()) - trivial_center_256(rank)
    if first <= 4:
        nonabelian = min(nonabelian, nonabelian_bound(rank))
    elif first <= 6:
        nonabelian = min(nonabelian, sum(
            per_center(rank, partition)
            for exponent in range(10 - first, 9)
            for partition in partitions(exponent)
        ))
    other = abelian.copy()
    del other[(1,) * 10], other[(1,) * 8 + (2,)]
    for partition, profiles in exponent_eight_profiles().items():
        other[partition] = min(other[partition], profile_bound(partition, profiles, rank))
    cyclic_eight = (1,) * 7 + (3,)
    other[cyclic_eight] = min(other[cyclic_eight], single_order_eight(rank))
    for partition in ((1,) * 6 + (2,) * 2, (1,) * 4 + (2,) * 3):
        other[partition] = min(other[partition], nontrivial_torsion_action(partition, rank))
    return nonabelian + sum(other.values()) + small_action(rank, first) + sum(
        large_action(rank, first, cyclic_four) for cyclic_four in (0, 1)
    )


@cache
def higher_class_bound(rank):
    abelian = abelian_seeds(rank)
    nonabelian = frattini_order_1024(rank) - sum(abelian.values()) - trivial_center_256(rank)
    other = abelian.copy()
    del other[(1,) * 10]
    cyclic_four = (1,) * 8 + (2,)
    other[cyclic_four] = min(other[cyclic_four], nontrivial_torsion_action(cyclic_four, rank, 6))
    for partition in ((1,) * 6 + (2,) * 2, (1,) * 4 + (2,) * 3, *exponent_eight_profiles()):
        other[partition] = min(other[partition], nontrivial_torsion_action(partition, rank))
    involutions = unitriangular_rank_counts(10)
    elementary = sum(
        basis_bound(sum(involutions[:action_rank + 1]), size)
        * extensions(rank, size, 10, action_rank, action_rank, True)
        for action_rank in (4, 5)
        for size in range(1, rank + 1)
    )
    return nonabelian + sum(other.values()) + elementary
