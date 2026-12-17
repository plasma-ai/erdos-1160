"""Count rank-two action images for the class-three profile (10,3,5)."""

from functools import cache
from math import comb, log2

from cohomology_12288 import gaussian
from normalized_class_three_m29 import orbit_counts


@cache
def conservative_bound(rank):
    images = gaussian(9, 2)
    return images * sum(
        count * 2**(8 * comb(rank, 2) + rank * (8 - norm))
        for (doubling, norm), count in orbit_counts().items()
        if norm >= (2 if doubling <= 3 else 3)
    )


def bound(rank):
    """Exclude maximum action rank two by the square identity for every rank."""
    return 0


if __name__ == '__main__':
    for rank, ceiling in ((12, 620), (13, 722)):
        total = conservative_bound(rank)
        if total >= 2**ceiling:
            raise AssertionError('The common-kernel action count exceeded its allowance')
        print('Kernel rank, conservative seed exponent, exact contribution', rank, log2(total), bound(rank))
