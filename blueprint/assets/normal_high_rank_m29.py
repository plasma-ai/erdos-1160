"""Bound normal-Sylow ranks 16 through 27 for groups of order 3*2^27."""

from functools import cache
from math import log2
from unittest.mock import patch

import larger_excess_seed_m27
import normal_rank_actions_m27
from cohomology_12288 import abelian_count, higman_lower, order_three_actions
from normal_class_three_m26 import whole_layer_count
from normal_high_rank_m27 import shear_replacement
from normal_middle_ranks_m26 import lift_exponent
from normal_rank_thirteen_m26 import refined_seed
from normal_rank_thirteen_m27 import LARGER_EXCESS
from normal_ranks_fourteen_fifteen_m28 import seed_pool, seed_pools, thin_class_three_seed
from order_12582912 import high_rank_32768, high_rank_tables, shear_orbit_count
from order_6291456 import frattini_order_512
from rank_six_65536 import profiles


def rank_sixteen_bound():
    rank, n = 16, 26
    pools = seed_pools(rank)
    maxima = dict.fromkeys(pools, -1)
    total = abelian_count(n + 1, rank)
    for derived in range(11):
        excess = n - rank - derived
        for group_class, first in profiles(n, rank, derived):
            profile = derived, group_class, first
            pool = seed_pool(*profile, excess)
            count = pools[pool]
            exponent = lift_exponent(n, rank, *profile)
            if profile == (10, 2, 10):
                count = min(count, shear_orbit_count(rank, 10))
            elif group_class in (2, 3) and excess <= 1:
                count = min(count, whole_layer_count(rank, excess, *profile))
                if group_class == 3 and excess == 0:
                    if derived - first >= 3:
                        action_count = normal_rank_actions_m27.class_three_seed(rank, derived, first)
                    else:
                        action_count = thin_class_three_seed(rank, derived, first)
                    count = min(count, action_count)
            elif profile in LARGER_EXCESS:
                count = min(count, larger_excess_seed_m27.bound(rank, excess, *profile))
            else:
                maxima[pool] = max(maxima[pool], exponent)
                continue
            total += count * 2**exponent
    return total + sum(pools[pool] * 2**exponent for pool, exponent in maxima.items()
                       if exponent >= 0)


@cache
def bounds():
    kernels = {
        16: rank_sixteen_bound(),
        17: refined_seed(17) + shear_replacement(17, 10),
        18: frattini_order_512(18) + shear_replacement(18, 9),
    }
    with patch.object(high_rank_tables, 'orbit_count', shear_orbit_count), patch.object(
        high_rank_32768, 'orbit_count', shear_orbit_count,
    ):
        kernels.update(high_rank_tables.bounds.__wrapped__(19))
    if set(kernels) != set(range(16, 28)):
        raise AssertionError('The calculation must cover ranks 16 through 27')
    return {
        rank: count * (2**rank + order_three_actions(rank))
        for rank, count in kernels.items()
    }


if __name__ == '__main__':
    subtotal = sum(bounds().values())
    numerator, denominator = higman_lower(19, 10)
    if 2**16 * subtotal * denominator >= numerator:
        raise AssertionError('The normal Sylow subtotal exceeded its comparison allowance')
    for rank, count in sorted(bounds().items()):
        print(rank, log2(count))
    print('High-rank subtotal log2', log2(subtotal))
