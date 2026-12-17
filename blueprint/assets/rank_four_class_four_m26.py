"""Count the exceptional rank-twelve, class-four seeds with first rank four."""

from collections import Counter
from math import comb, log2

from abelian_262144 import involution_bound, read_profile_counts
from cohomology_12288 import gaussian
from rank_seven_65536 import basis_bound
from rank_ten_4194304 import abelian_seeds, frattini_order_1024


D = 12
ELEMENTARY = (1,) * 10
ONE_CYCLIC_FOUR = (1,) * 8 + (2,)


def square_zero_maps(last_layer, rank, first):
    z = last_layer
    third_layer = 10 - first - z
    return sum(
        gaussian(z, j) * gaussian(third_layer, rank - j)
        * 2**((z - j) * (rank - j) + j * (third_layer - rank + j) + first * rank)
        for j in range(max(0, rank - third_layer), min(z, rank) + 1)
    )


def elementary_bound(generator_rank=D, first=4):
    total = 0
    exterior = comb(generator_rank, 2)
    for last_layer in range(1, 10 - first):
        cumulative = 1 + square_zero_maps(last_layer, 1, first)
        for rank in range(2, 1 + min(5, 10 - first)):
            cumulative += square_zero_maps(last_layer, rank, first)
            images = sum(basis_bound(cumulative, s) for s in range(1, generator_rank + 1))
            exponent = exterior * (10 - rank) + generator_rank * (10 - 2 * rank)
            total += images * 2**exponent
    return total


def cyclic_four_bound(generator_rank=D):
    profiles = read_profile_counts()[ONE_CYCLIC_FOUR]
    exponents = Counter()
    allowed = set()
    for (fixed_rank, minus, plus), count in profiles.items():
        if not minus:
            continue
        exponent = comb(generator_rank, 2) * fixed_rank + generator_rank * (10 - minus - plus)
        exponents[exponent] += count
        if fixed_rank < 9:
            allowed.add(exponent)

    cumulative = 1
    total = 0
    for exponent, count in sorted(exponents.items(), reverse=True):
        cumulative += count
        if exponent in allowed:
            total += (involution_bound(cumulative, generator_rank) - 1) * 2**exponent
    return total


def branch_bounds(rank=D, first=4):
    counts = abelian_seeds(rank)
    nonabelian = frattini_order_1024(rank) - sum(counts.values())
    other_abelian = sum(
        count for partition, count in counts.items()
        if partition not in (ELEMENTARY, ONE_CYCLIC_FOUR)
    )
    return elementary_bound(rank, first), cyclic_four_bound(rank), other_abelian, nonabelian


def bound(rank=D, first=4):
    return sum(branch_bounds(rank, first))


if __name__ == '__main__':
    counts = branch_bounds()
    if sum(counts) >= 2**703:
        raise AssertionError('The class-four seed count exceeded its comparison allowance')
    print('Rank-four class-four seed branches', [log2(count) for count in counts])
    print('Rank-four class-four seed exponent', log2(sum(counts)))
