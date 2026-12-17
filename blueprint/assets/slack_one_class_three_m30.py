"""Count class-three seeds with abelianization C4 times an elementary group."""

from functools import cache
from math import comb, log2, prod

from class_three_action_m30 import pivot_neighbors
from cohomology_12288 import gaussian, gl
from normal_class_three_m26 import whole_layer_count
from rank_seven_65536 import basis_bound


@cache
def action_images(source, width, pivot_rank, size):
    counts = [gaussian(width, rank) * prod(2**source - 2**i for i in range(rank))
              for rank in range(pivot_rank + 1)]
    neighbors = pivot_neighbors(source, width, pivot_rank)
    marked = counts[-1] * prod(max(0, neighbors - 2**i) for i in range(1, size))
    completions = gl(size) // (2**size - 1)
    pivot_multiplicity = 2**max(0, size - pivot_rank)
    return min(basis_bound(sum(counts), size), marked // (completions * pivot_multiplicity))


def extension_bound(rank, active, fixed, cyclic):
    inactive = rank - active
    exponent = fixed * comb(rank, 2) + rank * cyclic - comb(inactive, 2)
    return (inactive // 2 + 1) * 2**exponent


@cache
def bound(rank, derived, first):
    """Count the excess-one class-three profile when the third rank is at least three."""
    width = derived - first
    if width < 3:
        raise ValueError('The action count requires third rank at least three')
    kernel_exponent = derived + 1
    total = 0
    for source in (first + 1, first):
        elementary = source == first + 1
        for action_rank in range(2, min(source, width) + 1):
            minimum_size = (width + action_rank - 1) // action_rank
            for size in range(minimum_size, rank + 1):
                images = action_images(source, width, action_rank, size)
                if elementary:
                    for doubling in range(min(source, width) + 1):
                        fixed = kernel_exponent - max(doubling, action_rank)
                        norm = max(abs(doubling - action_rank), int(size > action_rank))
                        cyclic = kernel_exponent - action_rank - norm
                        total += images * extension_bound(rank, size, fixed, cyclic)
                else:
                    for doubling in range(min(source - 1, width) + 1):
                        fixed = min(kernel_exponent - action_rank, kernel_exponent - 1 - doubling)
                        norm = 1 + min(abs(doubling - action_rank),
                                       abs(doubling - action_rank + 1))
                        cyclic = kernel_exponent - action_rank - norm
                        types = 1 + int(doubling > 0) + int(doubling < width)
                        total += types * images * extension_bound(rank, size, fixed, cyclic)
    return total


if __name__ == '__main__':
    for rank in range(14, 21):
        old = whole_layer_count(rank, 1, 9, 3, 5)
        new = bound(rank, 9, 5)
        if 2**40 * new >= old:
            raise AssertionError('The class-three seed estimate exceeded its comparison allowance')
        print(rank, log2(new), log2(old) - log2(new))
