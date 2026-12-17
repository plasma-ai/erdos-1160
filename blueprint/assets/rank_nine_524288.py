"""Count rank-nine groups of order 524288 using their Frattini subgroups."""

from functools import cache
from math import comb, log2

import rank8_high_centers as high_centers
import rank8_small_centers as small_centers
from abelian_262144 import bound as abelian_bound
from cohomology_12288 import higman_lower, order_three_actions


RANK = 9


@cache
def branch_bounds():
    old_high = high_centers.RANK, high_centers.EXTERIOR, high_centers.RELATIONS
    old_small = small_centers.RELATIONS
    high_centers.RANK = RANK
    high_centers.EXTERIOR = comb(RANK, 2)
    high_centers.RELATIONS = comb(RANK + 1, 2)
    small_centers.RELATIONS = high_centers.RELATIONS
    high_centers.lift_bound.cache_clear()
    try:
        return {
            'Abelian Frattini subgroup': abelian_bound(RANK),
            'Frattini centers of order 128 or 256': high_centers.bound(),
            'Frattini centers of order at most 64': small_centers.bound(),
        }
    finally:
        high_centers.RANK, high_centers.EXTERIOR, high_centers.RELATIONS = old_high
        small_centers.RELATIONS = old_small
        high_centers.lift_bound.cache_clear()


def bound():
    return sum(branch_bounds().values())


if __name__ == '__main__':
    branches = branch_bounds()
    for (label, count), exponent in zip(branches.items(), (468, 454, 457), strict=True):
        assert count < 2**exponent
        print(label, count, log2(count))

    action_factor = 2**RANK + order_three_actions(RANK)
    assert action_factor == 755
    total = bound()
    weighted = total * action_factor
    numerator, denominator = higman_lower(13, 8)
    assert weighted < 2**478
    assert weighted * denominator < numerator
    print('Rank-nine bound', total, log2(total))
    print('Weighted rank-nine bound', weighted, log2(weighted))
