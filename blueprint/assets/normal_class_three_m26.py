"""Class-three seeds for the normal Sylow count with odd part three."""

from functools import cache
from math import comb

from cohomology_12288 import gaussian
from normal_rank_ten_m25 import extension_exponent
from rank_six_65536 import profiles


@cache
def jacobi_first_layer(d, first):
    dimension = comb(d + 1, 2)
    total = gaussian(d, 2) * gaussian(dimension - 1, first - 1) * 2**d
    for rank in range(2, min(d, first) + 1):
        exponent = (d - rank) * comb(rank + 1, 2) + rank * comb(rank, 2) + rank * d
        total += gaussian(d, rank) * gaussian(dimension - rank, first - rank) * 2**exponent
    return min(gaussian(dimension, first), total)


@cache
def whole_layer_count(d, slack, derived, group_class, first):
    if group_class == 2:
        return gaussian(comb(d + 1, 2), first)
    n = d + slack + derived
    total = 0
    for width in range(1, derived - first + 1):
        if (group_class - 1, first) not in profiles(n - width, d, derived - width):
            continue
        if group_class == 3:
            prev = jacobi_first_layer(d, first)
        else:
            prev = whole_layer_count(d, slack, derived - width, group_class - 1, first)
        next_dimension = extension_exponent(n - width, d, derived - width, group_class - 1, first)
        total += prev * gaussian(next_dimension, width)
    return total
