"""Normalize an action pivot and the doubling map together."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, log2, prod

from class_three_rank_action_m26 import action_counts, pivot_neighbors
from cohomology_12288 import gl
from normal_rank_actions_m27 import class_three_seed, rank_two_neighbors


SOURCE = 4
TARGET = 6


def reduce_row(row, basis):
    for vector in basis:
        row = min(row, row ^ vector)
    return row


def row_space(rows):
    basis = []
    for row in rows:
        row = reduce_row(row, basis)
        if row:
            basis = [min(vector, vector ^ row) for vector in basis]
            basis.append(row)
            basis.sort(reverse=True)
    return tuple(basis)


def canonical(rows, rank):
    basis = row_space(rows[rank:])
    reduced = tuple(reduce_row(row, basis) for row in rows[:rank])
    return (*reduced, *basis, *(0,) * (TARGET - rank - len(basis)))


def representatives(rank):
    spaces = {
        row_space(rows)
        for dimension in range(min(SOURCE, TARGET - rank) + 1)
        for rows in combinations(range(1, 2**SOURCE), dimension)
    }
    for basis in spaces:
        cosets = sorted({reduce_row(row, basis) for row in range(2**SOURCE)})
        for first in product(cosets, repeat=rank):
            yield (*first, *basis, *(0,) * (TARGET - rank - len(basis)))


def add_column(rows, destination, origin):
    return tuple(row ^ (((row >> origin) & 1) << destination) for row in rows)


def adjacent(rows, rank):
    for source in range(rank, SOURCE):
        for target in range(SOURCE):
            if source != target:
                yield canonical(add_column(rows, target, source), rank)
    for top in range(rank):
        for other in range(rank):
            if top != other:
                changed = list(rows)
                changed[top] ^= changed[other]
                yield canonical(add_column(changed, other, top), rank)


@cache
def orbit_counts(rank):
    pivot = tuple(2**i if i < rank else 0 for i in range(TARGET))
    unseen = set(representatives(rank))
    counts = Counter()
    while unseen:
        initial = unseen.pop()
        difference = tuple(a ^ b for a, b in zip(initial, pivot, strict=True))
        counts[len(row_space(initial)), len(row_space(difference))] += 1
        stack = [initial]
        while stack:
            for other in adjacent(stack.pop(), rank):
                if other in unseen:
                    unseen.remove(other)
                    stack.append(other)
    return counts


def normalized_bound(generators, rank):
    neighbors = rank_two_neighbors() if rank == 2 else pivot_neighbors(SOURCE, TARGET, rank)
    minimum_size = (TARGET + rank - 1) // rank
    images = {
        size: prod(max(0, neighbors - 2**j) for j in range(1, size))
        // (gl(size) // (2**size - 1))
        for size in range(minimum_size, generators + 1)
    }
    fixed_order = 10 - rank
    return sum(
        count * choices * 2**(fixed_order * comb(generators, 2)
                              + generators * (fixed_order - norm_rank))
        for (_, norm_rank), count in orbit_counts(rank).items()
        for size, choices in images.items()
        if norm_rank or size <= rank
    )


@cache
def bound(generators):
    rank_four = action_counts(generators, SOURCE, TARGET)[4] * sum(
        2**(6 * comb(generators, 2) + generators * (6 - abs(squares - 4)))
        for squares in range(5)
    )
    normalized = normalized_bound(generators, 2) + normalized_bound(generators, 3)
    return min(class_three_seed(generators, 10, 4), normalized + rank_four)


if __name__ == '__main__':
    for rank in (2, 3):
        print('Normalized doubling-map orbits', rank, sorted(orbit_counts(rank).items()))
    for generators in (10, 11, 12, 13):
        print(generators, log2(bound(generators)))
