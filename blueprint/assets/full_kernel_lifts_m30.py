"""Count grouped central lifts modulo all automorphisms of their kernel."""

from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod

from cohomology_12288 import gaussian, gl
from elementary_central_burnside import partitions
from normal_class_three_m26 import jacobi_first_layer
from rank_four_pencil_m28 import extension_exponent
from rank_six_65536 import profiles


@cache
def automorphism_order(partition):
    multiplicities = Counter(partition)
    endomorphisms = sum(min(a, b) for a in partition for b in partition)
    diagonal = sum(count**2 for count in multiplicities.values())
    return 2**(endomorphisms - diagonal) * prod(gl(count) for count in multiplicities.values())


@cache
def kernel_classes(dimension, width, largest_exponent):
    total = gaussian(dimension, width) if width <= dimension else 0
    for partition in partitions(width):
        if 1 < max(partition) <= largest_exponent and len(partition) <= dimension:
            total += 2**(width * dimension) // automorphism_order(partition)
    return total


@cache
def grouped_lifts(rank, n, derived, group_class, first, target, allow_same=True,
                  elementary_first=False):
    """Count grouped lifts, marking elementary rank-two layers at excess two."""
    if n == target:
        return 1
    excess = n - rank - derived
    largest_exponent = 1 + excess // 2
    dimension = extension_exponent(n, rank, derived, group_class, first)
    if elementary_first:
        largest_exponent = 1
        dimension = min(dimension, comb(rank + 1, 2) + 4 * derived - 4)
    minimum_class = max(2, group_class + (not allow_same))
    total = 0
    for width in range(1, target - n + 1):
        next_n = n + width
        next_derived = derived + width
        maximum = max((
            grouped_lifts(rank, next_n, next_derived, next_class, next_first, target,
                          False, elementary_first)
            for next_class, next_first in profiles(next_n, rank, next_derived)
            if minimum_class <= next_class <= group_class + 1
            and first <= next_first <= first + width * (next_class == 2)
        ), default=0)
        total += kernel_classes(dimension, width, largest_exponent) * maximum
    return total


@cache
def excess_two_seed_by_layer(rank, group_class):
    """Count (s,k,f)=(2,8,2), split by the first commutator layer type."""
    relations = comb(rank + 1, 2)
    first_layers = {
        2: 2 * jacobi_first_layer(rank, 2),
        3: 2**(2 * relations + 3) // automorphism_order((1, 2)),
    }
    totals = []
    for second, first_layer in first_layers.items():
        largest_exponent = second - 1
        total = 0
        for cuts in combinations(range(second + 1, 8), group_class - 3):
            count = first_layer
            intervals = zip((second, *cuts), (*cuts, 8), strict=True)
            for quotient_class, (before, after) in enumerate(intervals, start=2):
                dimension = extension_exponent(rank + 2 + before, rank, before, quotient_class, 2)
                if second == 2 and quotient_class >= 3:
                    dimension = min(dimension, relations + 4 * before - 4)
                count *= kernel_classes(dimension, after - before, largest_exponent)
            total += count
        totals.append(total)
    return tuple(totals)
