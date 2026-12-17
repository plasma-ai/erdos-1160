"""Group central lifts with a non-elementary lower central layer."""

from collections import Counter
from functools import cache
from math import comb, prod

from cohomology_12288 import gaussian, gl
from elementary_central_burnside import partitions
from rank_four_pencil_m28 import extension_exponent
from rank_six_65536 import profiles


@cache
def kernel_classes(dimension, width, largest_exponent):
    total = gaussian(dimension, width) if width <= dimension else 0
    for partition in partitions(width):
        if not 1 < max(partition) <= largest_exponent:
            continue
        multiplicities = Counter(partition)
        rank = len(partition)
        if rank > dimension:
            continue
        off_diagonal = comb(rank, 2) - sum(comb(count, 2) for count in multiplicities.values())
        parabolic = 2**off_diagonal * prod(gl(count) for count in multiplicities.values())
        total += 2**(width * dimension) // parabolic
    return total


@cache
def grouped_lifts(rank, n, derived, group_class, first, target, allow_same=True):
    if n == target:
        return 1
    excess = n - rank - derived
    largest_exponent = 1 + excess // 2
    dimension = extension_exponent(n, rank, derived, group_class, first)
    minimum_class = max(2, group_class + (not allow_same))
    total = 0
    for width in range(1, target - n + 1):
        next_n = n + width
        next_derived = derived + width
        maximum = max((
            grouped_lifts(rank, next_n, next_derived, next_class, next_first, target, False)
            for next_class, next_first in profiles(next_n, rank, next_derived)
            if minimum_class <= next_class <= group_class + 1
            and first <= next_first <= first + width * (next_class == 2)
        ), default=0)
        total += kernel_classes(dimension, width, largest_exponent) * maximum
    return total
