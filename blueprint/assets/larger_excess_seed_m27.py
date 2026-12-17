"""Count class-three and higher seeds with larger abelianization excess."""

from functools import cache
from itertools import combinations

from cohomology_12288 import gaussian
from elementary_central_burnside import partitions
from normal_class_three_m26 import jacobi_first_layer
from normal_rank_ten_m25 import extension_exponent


@cache
def coefficient_types(width, exponent):
    return sum(max(partition) <= exponent for partition in partitions(width))


@cache
def bound(rank, excess, derived, group_class, first):
    """Count the profile with fixed first commutator rank and excess at least two."""
    total = 0
    for partition in partitions(excess):
        if len(partition) > rank:
            continue
        abelianization = (1,) * (rank - len(partition)) + tuple(part + 1 for part in partition)
        exterior = sorted(min(a, b) for a, b in combinations(abelianization, 2))
        capacity = exterior[-first:]
        for second in range(first, derived - group_class + 3):
            for layer in partitions(second):
                if len(layer) != first or any(a > b for a, b in zip(layer, capacity, strict=True)):
                    continue
                exponent = max(layer)
                if exponent == 1:
                    initial = jacobi_first_layer(rank, first)
                else:
                    factors = (*abelianization, *exterior)
                    dimension = sum(min(a, b) for a in factors for b in layer)
                    initial = 2**dimension
                for cuts in combinations(range(second + 1, derived), group_class - 3):
                    after_third = cuts[0] if cuts else derived
                    if first == 1 and after_third - second > 2 * second:
                        continue
                    intervals = zip((second, *cuts), (*cuts, derived), strict=True)
                    count = initial
                    for quotient_class, (before, after) in enumerate(intervals, start=2):
                        width = after - before
                        n = rank + excess + before
                        dimension = extension_exponent(n, rank, before, quotient_class, first)
                        if exponent == 1:
                            count *= gaussian(dimension, width)
                        else:
                            count *= coefficient_types(width, exponent) * 2**(width * dimension)
                    total += count
    return total
