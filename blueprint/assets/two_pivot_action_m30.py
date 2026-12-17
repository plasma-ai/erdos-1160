"""Count rank-two action spaces of five by five matrices using two pivots."""

from collections import Counter
from functools import cache
from itertools import product
from math import comb, log2, prod

from class_three_action_m30 import rank_bound
from cohomology_12288 import gl
from normalized_class_three_m29 import PIVOT, canonical, orbit_counts
from normal_rank_actions_m27 import rank_at_most_two


def rows(columns):
    return tuple(sum(((column >> j) & 1) << i for i, column in enumerate(columns))
                 for j in range(5))


def pack(matrix):
    return sum(row << (5 * i) for i, row in enumerate(matrix))


@cache
def second_pivot_counts():
    neighbors = {0}
    second_pivots = Counter()
    for x in range(1, 32):
        for columns in product((0, x), repeat=5):
            if any(columns) and rank_at_most_two(a ^ b for a, b in zip(PIVOT, columns, strict=True)):
                neighbors.add(pack(rows(columns)))
        for y in range(x + 1, 32):
            z = x ^ y
            if z <= y:
                continue
            for columns in product((0, x, y, z), repeat=5):
                if len(set(columns) - {0}) < 2:
                    continue
                if rank_at_most_two(a ^ b for a, b in zip(PIVOT, columns, strict=True)):
                    matrix = rows(columns)
                    neighbors.add(pack(matrix))
                    if columns != PIVOT:
                        second_pivots[pack(canonical(matrix))] += 1
    if len(neighbors) != 7912:
        raise AssertionError('Unexpected single-pivot neighborhood')
    intersections = Counter()
    for second, count in second_pivots.items():
        size = sum((matrix ^ second) in neighbors for matrix in neighbors)
        intersections[size] += count
    return intersections


@cache
def normalized_rank_two(generators):
    images = 0
    for size in range(3, generators + 1):
        completions = sum(count * prod(max(0, intersection - 2**i) for i in range(2, size))
                          for intersection, count in second_pivot_counts().items())
        bases_per_pair = gl(size) // ((2**size - 1) * (2**size - 2))
        pivots_per_space = 2**(size - 2) - 1
        images += completions // (bases_per_pair * pivots_per_space)
    exterior = 8 * comb(generators, 2)
    return images * sum(count * 2**(exterior + generators * (8 - norm))
                        for (squares, norm), count in orbit_counts().items()
                        if norm >= (2 if squares <= 3 else 3))


@cache
def bound(generators):
    return normalized_rank_two(generators) + sum(rank_bound(generators, 10, 5, rank)
                                                for rank in range(3, 6))


if __name__ == '__main__':
    print('Second-pivot intersections', sorted(second_pivot_counts().items()))
    for generators in (12, 13):
        print(generators, log2(normalized_rank_two(generators)), log2(bound(generators)))
