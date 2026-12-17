"""Count normal-Sylow central lifts by elementary lower central blocks."""

from functools import cache

from cohomology_12288 import gaussian
from normal_rank_ten_m25 import extension_exponent
from rank_six_65536 import profiles


@cache
def elementary_lifts(n, rank, derived, group_class, first, target, allow_same=True):
    if n == target:
        return 1
    if n - rank - derived not in (0, 1):
        raise ValueError('The lower central layers must be elementary')
    exponent = extension_exponent(n, rank, derived, group_class, first)
    total = 0
    minimum_class = max(2, group_class + (not allow_same))
    for next_class in range(minimum_class, group_class + 2):
        if next_class == 3:
            continue
        for width in range(1, target - n + 1):
            next_derived = derived + width
            next_first = next_derived if next_class == 2 else first
            if (next_class, next_first) not in profiles(n + width, rank, next_derived):
                continue
            total += gaussian(exponent, width) * elementary_lifts(
                n + width, rank, next_derived, next_class, next_first, target, False
            )
    return total
