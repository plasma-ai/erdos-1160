"""Count class-three kernels with elementary abelianization and third width one or two."""

from functools import cache
from math import comb, log2

from cohomology_12288 import gaussian


@cache
def subspaces(dimension, maximum_rank):
    return sum(gaussian(dimension, rank) for rank in range(1, min(dimension, maximum_rank) + 1))


def extension_count(rank, derived, deviation, norm):
    fixed = derived - deviation
    return 2**(fixed * comb(rank, 2) + rank * (fixed - norm))


@cache
def bound(rank, derived, first):
    width = derived - first
    if width == 1:
        images = subspaces(first, rank)
        ordinary = (2 * images - 1) * extension_count(rank, derived, 1, 1)
        return ordinary + extension_count(rank, derived, 1, 0)
    if width != 2:
        raise ValueError('The third layer must have width one or two')

    rank_one = (min(first, width) + 1) * (2**first - 1) * extension_count(rank, derived, 1, 1)
    if first < 2:
        return rank_one

    images = subspaces(2 * first, rank)
    small_images = subspaces(2 * first, min(2, rank))
    rank_two = (
        images * extension_count(rank, derived, 2, 2)
        + (2 * images - small_images) * extension_count(rank, derived, 2, 1)
        + small_images * extension_count(rank, derived, 2, 0)
    )
    return rank_one + rank_two


if __name__ == '__main__':
    for rank, ceiling in ((12, 786), (13, 908)):
        total = bound(rank, 11, 9)
        if total >= 2**ceiling:
            raise AssertionError('The narrow-third-layer estimate exceeded its comparison allowance')
        print('Kernel rank and seed exponent', rank, log2(total))
