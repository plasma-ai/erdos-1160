"""Count groups with abelian Frattini subgroup of order 1024."""

from collections import Counter, defaultdict
from math import comb, log2
from pathlib import Path

from cohomology_12288 import order_three_actions
from elementary_central_burnside import partitions
from rank_seven_32768 import unitriangular_rank_counts
from rank_seven_65536 import (
    basis_bound,
    negation_neighborhood,
    rank_one_images,
    small_deviation_count,
)


HERE = Path(__file__).resolve().parent
RANK = 8


def involution_bound(number, generator_rank):
    return sum(basis_bound(number, rank) for rank in range(generator_rank + 1))


def read_involution_counts():
    counts = {}
    for label, number in map(str.split, (HERE / 'abelian_involutions_1024.txt').read_text().splitlines()):
        partition = (10,) if label == '10' else tuple(map(int, label))
        assert partition not in counts
        counts[partition] = int(number)
    assert set(counts) == set(partitions(10))
    return counts


def read_profile_counts():
    profiles = defaultdict(Counter)
    path = HERE / 'abelian_131072_involution_profiles.txt'
    for line in path.read_text().splitlines():
        high, fixed_rank, minus, plus, count = map(int, line.split())
        partition = (1,) * (10 - 2 * high) + (2,) * high
        assert profiles[partition][fixed_rank, minus, plus] == 0
        assert count > 0 and 0 <= fixed_rank <= len(partition)
        assert 0 <= minus + plus <= 10
        profiles[partition][fixed_rank, minus, plus] = count
    assert set(profiles) == {(1,) * (10 - 2 * r) + (2,) * r for r in (1, 2, 3)}
    profiles[(1,) * 10] = Counter({
        (10 - rank, rank, rank): count
        for rank, count in enumerate(unitriangular_rank_counts(10))
        if count
    })
    return profiles


def profile_bound(partition, profiles, generator_rank):
    exterior = comb(generator_rank, 2)
    relations = comb(generator_rank + 1, 2)
    rank = len(partition)
    assert profiles[rank, 0, 10 - rank] == 1
    exponents = Counter()
    for (fixed_rank, minus, plus), count in profiles.items():
        if minus:
            exponent = exterior * fixed_rank + generator_rank * (10 - minus - plus)
            exponents[exponent] += count
    possible_count = 1
    result = 2**(relations * rank)
    for exponent, count in sorted(exponents.items(), reverse=True):
        possible_count += count
        result += (involution_bound(possible_count, generator_rank) - 1) * 2**exponent
    return result


def general_bound(partition, full, generator_rank):
    exterior = comb(generator_rank, 2)
    relations = comb(generator_rank + 1, 2)
    rank = len(partition)
    high_exponent = 7 * exterior + generator_rank * min(rank, 7 - max(0, rank - 7))
    low = min(full, small_deviation_count(partition))
    sparse = min(low, negation_neighborhood(rank))
    sparse_exponent = 8 * exterior + generator_rank * min(rank, 7)
    if rank == 8:
        sparse_exponent = max(sparse_exponent, relations * rank)
    rank_one = sum(rank_one_images(rank, s, rank == 10) for s in range(1, generator_rank + 1))
    return (
        2 * 2**(relations * rank)
        + involution_bound(full, generator_rank) * 2**high_exponent
        + involution_bound(low, generator_rank) * 2**(8 * exterior + 6 * generator_rank)
        + involution_bound(sparse, generator_rank) * 2**sparse_exponent
        + rank_one * 2**(9 * exterior + generator_rank * min(rank, 8))
    )


def branch_bounds(generator_rank):
    all_counts = read_involution_counts()
    profiles_by_type = read_profile_counts()
    result = {}
    for partition, count in all_counts.items():
        if partition in profiles_by_type:
            profiles = profiles_by_type[partition]
            assert sum(profiles.values()) == count
            result[partition] = profile_bound(partition, profiles, generator_rank)
        else:
            result[partition] = general_bound(partition, count, generator_rank)
    return result


def bound(generator_rank=RANK):
    return sum(branch_bounds(generator_rank).values())


if __name__ == '__main__':
    upper = bound()
    action_factor = 2**RANK + order_three_actions(RANK)
    assert action_factor == 499
    weighted = upper * action_factor
    assert weighted < 2**406
    print(f'Abelian kernel bound {upper}')
    print(f'Weighted abelian kernel bound {weighted}')
    print(f'Weighted bound bit length {weighted.bit_length()}, log2 {log2(weighted)}')
