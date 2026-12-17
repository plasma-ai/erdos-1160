"""Normalize a doubling map relative to a rectangular action pivot."""

from collections import Counter
from functools import cache
from itertools import combinations, product

from normal_rank_actions_m27 import rank_at_most_two
from rank_two_pivot_seed_m28 import add_column, reduce_row, row_space


FOUR_COLUMN_NEIGHBOR_COUNTS = {6: 9736, 7: 27784, 8: 88456}


def canonical(rows, pivot_rank):
    basis = row_space(rows[pivot_rank:])
    top = tuple(reduce_row(row, basis) for row in rows[:pivot_rank])
    return (*top, *basis, *(0,) * (len(rows) - pivot_rank - len(basis)))


def representatives(source, target, pivot_rank):
    lower_spaces = {
        row_space(rows)
        for dimension in range(min(source, target - pivot_rank) + 1)
        for rows in combinations(range(1, 2**source), dimension)
    }
    for basis in lower_spaces:
        cosets = sorted({reduce_row(row, basis) for row in range(2**source)})
        for top in product(cosets, repeat=pivot_rank):
            yield (*top, *basis, *(0,) * (target - pivot_rank - len(basis)))


def adjacent(rows, source, pivot_rank):
    for origin in range(pivot_rank, source):
        for destination in range(source):
            if origin != destination:
                yield canonical(add_column(rows, destination, origin), pivot_rank)
    for top in range(pivot_rank):
        for other in range(pivot_rank):
            if top != other:
                changed = list(rows)
                changed[top] ^= changed[other]
                yield canonical(add_column(changed, other, top), pivot_rank)


@cache
def orbit_counts(source, target, pivot_rank):
    pivot = tuple(2**i if i < pivot_rank else 0 for i in range(target))
    unseen = set(representatives(source, target, pivot_rank))
    counts = Counter()
    while unseen:
        initial = unseen.pop()
        difference = tuple(x ^ y for x, y in zip(initial, pivot, strict=True))
        counts[len(row_space(initial)), len(row_space(difference))] += 1
        stack = [initial]
        while stack:
            for other in adjacent(stack.pop(), source, pivot_rank):
                if other in unseen:
                    unseen.remove(other)
                    stack.append(other)
    return counts


@cache
def rank_two_neighbors(source, target):
    pivot = (1, 2, *(0,) * (source - 2))
    total = 1
    for x in range(1, 2**target):
        for columns in product((0, x), repeat=source):
            if any(columns) and rank_at_most_two(a ^ b for a, b in zip(pivot, columns, strict=True)):
                total += 1
        for y in range(x + 1, 2**target):
            z = x ^ y
            if z <= y:
                continue
            for columns in product((0, x, y, z), repeat=source):
                if len(set(columns) - {0}) < 2:
                    continue
                if rank_at_most_two(a ^ b for a, b in zip(pivot, columns, strict=True)):
                    total += 1
    return total


if __name__ == '__main__':
    for width, expected in FOUR_COLUMN_NEIGHBOR_COUNTS.items():
        if rank_two_neighbors(4, width) != expected:
            raise AssertionError(f'Unexpected rank-two neighborhood at width {width}')
        print(width, expected)
