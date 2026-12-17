"""Count larger-excess seeds separately by the exponent of the first layer."""

from functools import cache
from itertools import combinations

from class_two_profiles_m30 import abelianizations, automorphism_count
from cohomology_12288 import gaussian
from elementary_central_burnside import partitions
from grouped_larger_excess_m29 import kernel_classes
from higher_tensor_m30 import extension_exponent
from normal_class_three_m26 import jacobi_first_layer


@cache
def bounds(rank, excess, derived, group_class, first):
    totals = {False: 0, True: 0}
    for abelianization in abelianizations(rank, excess):
        exterior = sorted(min(a, b) for a, b in combinations(abelianization, 2))
        capacity = exterior[-first:]
        for second in range(first, derived - group_class + 3):
            for layer in partitions(second):
                if len(layer) != first or any(a > b for a, b in zip(layer, capacity, strict=True)):
                    continue
                exponent = max(layer)
                elementary = exponent == 1
                if elementary:
                    initial = jacobi_first_layer(rank, first)
                else:
                    cohomology = sum(min(a, b) for a in (*abelianization, *exterior) for b in layer)
                    initial = 2**cohomology // automorphism_count(layer)
                for cuts in combinations(range(second + 1, derived), group_class - 3):
                    after_third = cuts[0] if cuts else derived
                    if first == 1 and after_third - second > 2 * second:
                        continue
                    count = initial
                    maximum = exponent
                    intervals = zip((second, *cuts), (*cuts, derived), strict=True)
                    for quotient_class, (before, after) in enumerate(intervals, start=2):
                        width = after - before
                        n = rank + excess + before
                        dim = extension_exponent(n, rank, before, quotient_class, first, elementary)
                        if elementary:
                            count *= gaussian(dim, width)
                        else:
                            count *= kernel_classes(dim, width, maximum)
                        maximum = min(maximum, width)
                    totals[elementary] += count
    return totals
