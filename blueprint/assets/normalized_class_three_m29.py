"""Count class-three seeds with two commutator layers of rank five."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, log2, prod

from class_three_rank_action_m26 import action_counts
from cohomology_12288 import gl
from normal_rank_actions_m27 import rank_at_most_two
from rank_two_pivot_seed_m28 import add_column, reduce_row, row_space


WIDTH = 5
PIVOT_RANK = 2
PIVOT = (1, 2, 0, 0, 0)


@cache
def pivot_neighbors():
    """Count matrices of rank at most two on both sides of the rank-two pivot."""
    count = 1
    for x in range(1, 2**WIDTH):
        for columns in product((0, x), repeat=WIDTH):
            if any(columns) and rank_at_most_two(a ^ b for a, b in zip(PIVOT, columns, strict=True)):
                count += 1
        for y in range(x + 1, 2**WIDTH):
            z = x ^ y
            if z <= y:
                continue
            for columns in product((0, x, y, z), repeat=WIDTH):
                if len(set(columns) - {0}) < 2:
                    continue
                if rank_at_most_two(a ^ b for a, b in zip(PIVOT, columns, strict=True)):
                    count += 1
    return count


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
    for top, other in ((0, 1), (1, 0)):
        changed = list(rows)
        changed[top] ^= changed[other]
        yield canonical(add_column(changed, other, top))


@cache
def orbit_counts():
    unseen = set(representatives())
    counts = Counter()
    while unseen:
        initial = unseen.pop()
        difference = tuple(a ^ b for a, b in zip(initial, PIVOT, strict=True))
        counts[len(row_space(initial)), len(row_space(difference))] += 1
        stack = [initial]
        while stack:
            for other in adjacent(stack.pop()):
                if other in unseen:
                    unseen.remove(other)
                    stack.append(other)
    return counts


@cache
def bound(rank):
    """Bound the profile with elementary abelianization and (k,c,f)=(10,3,5)."""
    neighbors = pivot_neighbors()
    image_count = sum(
        prod(max(0, neighbors - 2**j) for j in range(1, size))
        // (gl(size) // (2**size - 1))
        for size in range(3, rank + 1)
    )
    exterior = comb(rank, 2)
    rank_two = image_count * sum(
        count * 2**(8 * exterior + rank * (8 - norm))
        for (doubling, norm), count in orbit_counts().items()
        if norm >= (2 if doubling <= 3 else 3)
    )
    higher_rank = sum(
        images * 2**((10 - action_rank) * exterior
                     + rank * (10 - action_rank - abs(squares - action_rank)))
        for action_rank, images in action_counts(rank, WIDTH, WIDTH).items()
        if action_rank >= 3
        for squares in range(WIDTH + 1)
    )
    return rank_two + higher_rank


if __name__ == '__main__':
    if pivot_neighbors() != 7912:
        raise AssertionError('Unexpected exact pivot neighborhood')
    print('Doubling and norm rank orbits', sorted(orbit_counts().items()))
    for generators, ceiling in ((12, 656), (13, 748)):
        upper = bound(generators)
        if upper >= 2**ceiling:
            raise AssertionError('The class-three seed exceeded its comparison')
        print(generators, log2(upper))
