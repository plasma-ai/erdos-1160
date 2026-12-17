"""Bound the ranks with Frattini order at most 2^11 in the odd-three case."""

from fractions import Fraction
from functools import cache
from math import comb, log2
from unittest.mock import patch

import larger_excess_seed_m27
import narrow_third_layer_m29
import normal_rank_actions_m27
from cohomology_12288 import abelian_count, higman_lower, order_three_actions
from normal_class_three_m26 import whole_layer_count
from normal_high_rank_m27 import shear_replacement
from normal_rank_thirteen_m26 import refined_seed
from normal_ranks_fourteen_fifteen_m28 import seed_pool, seed_pools, thin_class_three_seed
from order_12582912 import high_rank_32768, high_rank_tables, shear_orbit_count
from order_6291456 import frattini_order_512
from rank_four_pencil_m28 import extension_exponent
from rank_six_65536 import profiles


def one_lift_bound(rank):
    n = rank + 10
    pools = seed_pools(rank)
    maxima = dict.fromkeys(pools, -1)
    total = abelian_count(n + 1, rank)
    total += shear_orbit_count(rank, 11)
    total += narrow_third_layer_m29.bound(rank, 11, 10)
    for derived in range(11):
        excess = n - rank - derived
        for group_class, first in profiles(n, rank, derived):
            profile = derived, group_class, first
            pool = seed_pool(*profile, excess)
            count = pools[pool]
            exponent = extension_exponent(n, rank, *profile)
            if profile == (10, 2, 10):
                continue
            if group_class in (2, 3) and excess <= 1:
                count = min(count, whole_layer_count(rank, excess, *profile))
                if group_class == 3 and excess == 0:
                    if derived - first >= 3:
                        action_count = normal_rank_actions_m27.class_three_seed(rank, derived, first)
                    else:
                        action_count = thin_class_three_seed(rank, derived, first)
                    count = min(count, action_count)
            elif group_class >= 3 and excess >= 2:
                count = min(count, larger_excess_seed_m27.bound(rank, excess, *profile))
            else:
                maxima[pool] = max(maxima[pool], exponent)
                continue
            total += count * 2**exponent
    return total + sum(pools[pool] * 2**exponent for pool, exponent in maxima.items()
                       if exponent >= 0)


def presentation_exponent(n, corank):
    rank = n - corank
    return (comb(corank + 1, 3) + corank**2 * rank
            + corank * comb(rank + 1, 2) + 2 * rank + 1)


@cache
def bounds(exponent):
    if exponent >= 77:
        n = exponent - 2
        return {n - corank: 2**presentation_exponent(n, corank)
                for corank in range(12)}
    rank = exponent - 13
    kernels = {
        rank: one_lift_bound(rank),
        rank + 1: refined_seed(rank + 1) + shear_replacement(rank + 1, 10),
        rank + 2: frattini_order_512(rank + 2) + shear_replacement(rank + 2, 9),
    }
    with patch.object(high_rank_tables, 'orbit_count', shear_orbit_count), patch.object(
        high_rank_32768, 'orbit_count', shear_orbit_count,
    ):
        kernels.update(high_rank_tables.bounds.__wrapped__(rank + 3))
    if set(kernels) != set(range(rank, exponent - 1)):
        raise AssertionError('The calculation must cover every assigned rank')
    return {
        generators: count * (2**generators + order_three_actions(generators))
        for generators, count in kernels.items()
    }


@cache
def largest_higman(exponent):
    return max((Fraction(*higman_lower(rank, exponent - rank)), rank)
               for rank in range(1, exponent))


if __name__ == '__main__':
    for exponent in range(30, 77):
        higman, optimal_rank = largest_higman(exponent)
        threshold = log2(higman.numerator) - log2(higman.denominator)
        terms = bounds(exponent)
        total = sum(terms.values())
        if 2**14 * total >= higman:
            raise AssertionError(f'The normal Sylow subtotal exceeded its allowance at {exponent}')
        upper = log2(total)
        print(exponent, optimal_rank, threshold, upper, threshold - upper, flush=True)
