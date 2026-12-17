"""Count rank-three action images for the two width-five commutator layers."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, log2, prod

from class_three_rank_action_m26 import pivot_neighbors
from cohomology_12288 import gl
from rank_two_pivot_seed_m28 import add_column, reduce_row, row_space


WIDTH = 5
PIVOT_RANK = 3
PIVOT = (1, 2, 4, 0, 0)


def canonical(rows):
    basis = row_space(rows[PIVOT_RANK:])
    top = tuple(reduce_row(row, basis) for row in rows[:PIVOT_RANK])
    return (*top, *basis, *(0,) * (WIDTH - PIVOT_RANK - len(basis)))


def representatives():
    spaces = {
        row_space(rows)
        for rank in range(WIDTH - PIVOT_RANK + 1)
        for rows in combinations(range(1, 2**WIDTH), rank)
    }
    for basis in spaces:
        cosets = sorted({reduce_row(row, basis) for row in range(2**WIDTH)})
        for top in product(cosets, repeat=PIVOT_RANK):
            yield (*top, *basis, *(0,) * (WIDTH - PIVOT_RANK - len(basis)))


def adjacent(rows):
    for source in range(PIVOT_RANK, WIDTH):
        for target in range(WIDTH):
            if source != target:
                yield canonical(add_column(rows, target, source))
    for top in range(PIVOT_RANK):
        for other in range(PIVOT_RANK):
            if top != other:
                changed = list(rows)
                changed[top] ^= changed[other]
                yield canonical(add_column(changed, other, top))


@cache
def orbit_counts():
    unseen = set(representatives())
    counts = Counter()
    while unseen:
        initial = unseen.pop()
        norm = tuple(a ^ b for a, b in zip(initial, PIVOT, strict=True))
        counts[len(row_space(norm))] += 1
        stack = [initial]
        while stack:
            for other in adjacent(stack.pop()):
                if other in unseen:
                    unseen.remove(other)
                    stack.append(other)
    return counts


@cache
def bound(rank):
    """Bound class-three seeds with (k,f)=(10,5) and maximal action rank three."""
    neighbors = pivot_neighbors(WIDTH, WIDTH, PIVOT_RANK)
    count = 0
    for size in range(2, rank + 1):
        bases = prod(max(0, neighbors - 2**j) for j in range(1, size))
        images = bases // (gl(size) // (2**size - 1))
        for norm, orbits in orbit_counts().items():
            if norm or size <= PIVOT_RANK:
                exponent = 7 * comb(rank, 2) + rank * (7 - norm)
                count += orbits * images * 2**exponent
    return count


if __name__ == '__main__':
    print('Ranks of cyclic norms by orbit', sorted(orbit_counts().items()))
    for rank, ceiling in ((12, 635), (13, 725)):
        total = bound(rank)
        if total >= 2**ceiling:
            raise AssertionError('The maximal-rank-three estimate exceeded its allowance')
        print('Kernel rank and seed exponent', rank, log2(total))
