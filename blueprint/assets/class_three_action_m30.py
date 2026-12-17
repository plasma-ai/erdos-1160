"""Count class-three seeds using exact rank-pivot neighborhoods and norm ranks."""

from functools import cache
from math import comb, log2, prod

from cohomology_12288 import gaussian, gl
from rank_seven_65536 import basis_bound


@cache
def pivot_neighbors(source, target, pivot_rank):
    """Count M for which M and M plus a fixed pivot both have rank at most pivot_rank."""
    exact = {}
    for left in range(pivot_rank + 1):
        for right in range(pivot_rank + 1):
            contained = 0
            for intersection in range(min(left, right) + 1):
                span = left + right - intersection
                if pivot_rank <= span <= target:
                    choices = gaussian(target - pivot_rank, span - pivot_rank)
                    choices *= gaussian(span, left) * gaussian(left, intersection)
                    exponent = (left - intersection) * (right - intersection)
                    contained += choices * 2**(exponent + source * intersection)
            lower_ranks = sum(
                count * gaussian(target - a, left - a) * gaussian(target - b, right - b)
                for (a, b), count in exact.items() if a <= left and b <= right
            )
            exact[left, right] = contained - lower_ranks
    return sum(exact.values())


def norm_rank(width, squares, action_rank, dimension):
    lower = abs(squares - action_rank)
    if action_rank == 2:
        if width - squares >= 3:
            lower = max(lower, 2)
        if squares < width:
            lower = max(lower, squares - 1)
    if squares == action_rank and dimension > action_rank:
        lower = max(lower, 1)
    return lower


@cache
def rank_bound(generators, derived, first, action_rank):
    width = derived - first
    rank_counts = [
        gaussian(width, rank) * prod(2**first - 2**j for j in range(rank))
        for rank in range(action_rank + 1)
    ]
    neighbors = pivot_neighbors(first, width, action_rank)
    fixed = derived - action_rank
    exterior = fixed * comb(generators, 2)
    minimum_dimension = (width + action_rank - 1) // action_rank
    total = 0
    for size in range(minimum_dimension, generators + 1):
        marked = rank_counts[-1] * prod(max(0, neighbors - 2**i) for i in range(1, size))
        bases_per_pivot = gl(size) // (2**size - 1)
        pivots_per_space = 2**max(0, size - action_rank)
        image_count = min(basis_bound(sum(rank_counts), size),
                          marked // (bases_per_pivot * pivots_per_space))
        for squares in range(min(first, width) + 1):
            positive = fixed - norm_rank(width, squares, action_rank, size)
            total += image_count * 2**(exterior + generators * positive)
    return total


@cache
def bound(generators, derived, first):
    if derived - first < 3:
        raise ValueError('The third layer must have dimension at least three')
    return sum(rank_bound(generators, derived, first, rank)
               for rank in range(2, min(first, derived - first) + 1))


if __name__ == '__main__':
    for source, target, rank, expected in ((4, 6, 2, 9736), (5, 5, 2, 7912), (5, 6, 3, 2749888)):
        if pivot_neighbors(source, target, rank) != expected:
            raise AssertionError('Unexpected pivot-neighborhood count')
    for derived, first, ceiling in ((11, 5, 855), (12, 5, 958), (10, 6, 768)):
        total = bound(13, derived, first)
        if total >= 2**ceiling:
            raise AssertionError('The class-three action estimate exceeded its comparison')
        print(derived, first, log2(total))
