"""Count large cyclic-four actions for the first-rank-five class-four seed."""

from functools import cache
from math import comb, log2

from cohomology_12288 import gaussian
from rank_four_class_four_m26 import square_zero_maps
from rank_seven_65536 import basis_bound


FIRST = 5
WIDTH = 5


def norm_drops(last_layer, action_rank, line_in_last):
    """Bound rank-r maps whose norm has rank r-1 for one compatible flag type."""
    total = 0
    z = last_layer
    for intersection in range(max(0, action_rank - WIDTH + z), min(z, action_rank) + 1):
        if line_in_last:
            if intersection == 0:
                continue
            quotient_rank = action_rank - intersection
            images = gaussian(z - 1, intersection - 1) * gaussian(WIDTH - z, quotient_rank)
        else:
            if intersection == action_rank:
                continue
            quotient_rank = action_rank - 1 - intersection
            images = gaussian(z, intersection) * gaussian(WIDTH - z - 1, quotient_rank)
        if not images:
            continue
        choices = (z - intersection) * quotient_rank
        choices += (FIRST + 1) * (action_rank - 1)
        choices += (WIDTH - z - action_rank + intersection) * (intersection - line_in_last)
        total += images * 2**choices
    return total


@cache
def bound(generators=13):
    total = 0
    for last_layer in range(1, WIDTH):
        for action_rank in range(3, WIDTH + 1):
            smaller = sum(square_zero_maps(last_layer, r, FIRST) for r in range(action_rank))
            maximal = square_zero_maps(last_layer, action_rank, FIRST)
            extension_exponent = (10 - action_rank) * comb(generators, 2)
            extension_exponent += generators * (10 - 2 * action_rank)
            unrestricted = sum(basis_bound(smaller + maximal, size)
                               for size in range(1, generators + 1))
            for line_in_last in (False, True):
                dropping = min(maximal, norm_drops(last_layer, action_rank, line_in_last))
                restricted = sum(basis_bound(smaller + dropping, size)
                                 for size in range(1, generators + 1))
                total += unrestricted * 2**extension_exponent
                total += restricted * 2**(extension_exponent + generators)
    return total


if __name__ == '__main__':
    value = bound()
    if value >= 2**741:
        raise AssertionError('The large cyclic-four action bound exceeded its comparison ceiling')
    print('Large cyclic-four action seed exponent', log2(value))
