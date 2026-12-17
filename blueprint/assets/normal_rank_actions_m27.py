"""Sharpen the class-three and class-four seed action counts at exponent 27."""

from functools import cache
from itertools import product
from math import comb, log2, prod

from abelian_262144 import profile_bound
from class_three_rank_action_m26 import action_counts
from cohomology_12288 import gaussian, gl
from normal_rank_thirteen_m26 import exponent_eight_profiles
from rank_four_class_four_m26 import square_zero_maps
from rank_seven_65536 import basis_bound
from rank_ten_4194304 import abelian_seeds, frattini_order_1024


def rank_at_most_two(columns):
    basis = []
    for column in columns:
        for vector in basis:
            column = min(column, column ^ vector)
        if column:
            if len(basis) == 2:
                return False
            basis.append(column)
            basis.sort(reverse=True)
    return True


@cache
def rank_two_neighbors():
    """Count 6 by 4 matrices with rank at most two before and after the pivot."""
    pivot = (1, 2, 0, 0)
    count = 1
    for x in range(1, 64):
        for columns in product((0, x), repeat=4):
            if any(columns) and rank_at_most_two(a ^ b for a, b in zip(pivot, columns)):
                count += 1
        for y in range(x + 1, 64):
            z = x ^ y
            if z <= y:
                continue
            for columns in product((0, x, y, z), repeat=4):
                if len(set(columns) - {0}) < 2:
                    continue
                if rank_at_most_two(a ^ b for a, b in zip(pivot, columns)):
                    count += 1
    return count


@cache
def class_three_seed(generators, derived, first):
    """Count class-three seeds with elementary abelianization and third-layer rank at least three."""
    width = derived - first
    if width < 3:
        raise ValueError('The third layer must have dimension at least three')
    counts = action_counts(generators, first, width).copy()
    if (first, width) == (4, 6):
        neighbors = rank_two_neighbors()
        pivots = gaussian(6, 2) * 15 * 14
        counts[2] = min(counts[2], sum(
            pivots * prod(max(0, neighbors - 2**j) for j in range(1, size))
            // (gl(size) // (2**size - 1) * 2**max(0, size - 2))
            for size in range(1, generators + 1)
        ))
    return sum(
        count * 2**((derived - rank) * comb(generators, 2)
                    + generators * (derived - rank - abs(squares - rank)))
        for rank, count in counts.items()
        for squares in range(min(first, width) + 1)
    )


def class_four_small_action(generators, cyclic_four):
    flag_count = (2**10 - 1) * (2**9 - 1) if cyclic_four else 1
    action_types = sum(
        (2**15)**(size - 2) // prod(2**size - 2**j for j in range(2, size))
        for size in range(2, generators + 1)
    )
    exponent = 8 * comb(generators, 2) + (6 + cyclic_four) * generators
    return flag_count * action_types * 2**exponent


def class_four_large_action(generators, first, cyclic_four):
    total = 0
    flag_count = 1 + cyclic_four
    for layer in range(1, 10 - first):
        cumulative = sum(square_zero_maps(layer, rank, first) for rank in range(3))
        for rank in range(3, 6):
            cumulative += square_zero_maps(layer, rank, first)
            actions = sum(basis_bound(cumulative, size) for size in range(1, generators + 1))
            exponent = (10 - rank) * comb(generators, 2)
            exponent += generators * (10 - 2 * rank + cyclic_four)
            total += flag_count * actions * 2**exponent
    return total


@cache
def class_four_seed(generators, first):
    """Count class-four seeds with elementary abelianization and derived order 1024."""
    abelian = abelian_seeds(generators)
    nonabelian = frattini_order_1024(generators) - sum(abelian.values())
    counts = abelian.copy()
    for partition, profiles in exponent_eight_profiles().items():
        counts[partition] = min(counts[partition], profile_bound(partition, profiles, generators))
    del counts[(1,) * 10], counts[(1,) * 8 + (2,)]
    return nonabelian + sum(counts.values()) + sum(
        class_four_small_action(generators, cyclic_four)
        + class_four_large_action(generators, first, cyclic_four)
        for cyclic_four in (0, 1)
    )


if __name__ == '__main__':
    neighbors = rank_two_neighbors()
    if neighbors != 9736:
        raise AssertionError('The rank-two pivot count differs from the comparison')
    print('Rank-two pivot neighbors', neighbors)
    for generators in (11, 12, 13):
        print(generators, log2(class_three_seed(generators, 10, 4)),
              log2(class_four_seed(generators, 4)), log2(class_four_seed(generators, 5)))
