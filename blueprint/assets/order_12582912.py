"""Bound groups of order 3*2^22 by Sylow structure and kernel rank."""

from functools import cache
from math import log2, prod
from unittest.mock import patch

import high_rank_32768
import ranks_9_to_17_131072 as high_rank_tables
from cohomology_12288 import gaussian, higman_lower, order_three_actions
from elementary_central_burnside import fixed_subspaces
from lower_ranks_4194304 import bounds as ranks_seven_to_nine
from order_6291456 import frattini_order_512
from radical_tensor_32768 import rank_bound as low_rank_bound
from rank_six_65536 import profiles
from rank_ten_4194304 import bound as rank_ten
from rank_ten_4194304 import extension_exponent, frattini_order_1024
from s3_whole_layers import bounds as neither_normal_bounds


@cache
def shear_orbit_count(dimension, corank):
    target = dimension // 2
    source = dimension - target
    total = 0
    for rank in range(target + 1):
        matrix = [1 << index for index in range(dimension)]
        for index in range(rank):
            matrix[target + index] |= 1 << index
        multiplicity = gaussian(target, rank) * prod(2**source - 2**i for i in range(rank))
        total += multiplicity * fixed_subspaces(matrix, 1, corank)
    orbits, remainder = divmod(total, 2**(target * source))
    if remainder:
        raise AssertionError('The shear orbit count is not an integer')
    return orbits


def high_rank_bounds():
    with patch.object(high_rank_tables, 'orbit_count', shear_orbit_count), patch.object(
        high_rank_32768, 'orbit_count', shear_orbit_count,
    ):
        return high_rank_tables.bounds.__wrapped__(14)


def maximum_lift(rank):
    return max(extension_exponent(21, rank, derived, group_class, first)
               for derived in range(22 - rank)
               for group_class, first in profiles(21, rank, derived))


@cache
def kernel_rank_bounds():
    ranks = {1: 1}
    for rank in range(2, 7):
        ranks[rank] = low_rank_bound(22, rank)
    ranks.update(ranks_seven_to_nine(22))
    ranks[10] = rank_ten()
    ranks[11] = frattini_order_1024(11) * 2**maximum_lift(11)
    ranks[12] = frattini_order_1024(12)
    ranks[13] = frattini_order_512(13)
    ranks.update(high_rank_bounds())
    if set(ranks) != set(range(1, 23)):
        raise AssertionError('The kernel rank bounds do not cover ranks one through twenty-two')
    return ranks


@cache
def normal_sylow_bound():
    return sum(number * (2**rank + order_three_actions(rank))
               for rank, number in kernel_rank_bounds().items())


@cache
def neither_normal_bound():
    return sum(neither_normal_bounds(21).values())


def bound():
    return normal_sylow_bound() + neither_normal_bound()


if __name__ == '__main__':
    numerator, denominator = higman_lower(15, 9)
    print('Higman lower exponent', log2(numerator) - log2(denominator), flush=True)
    for rank, number in kernel_rank_bounds().items():
        contribution = number * (2**rank + order_three_actions(rank))
        print('Rank', rank, 'normal-Sylow upper exponent', log2(contribution), flush=True)
    normal = normal_sylow_bound()
    neither = neither_normal_bound()
    upper = bound()
    if normal >= 2**770 or neither >= 2**725:
        raise AssertionError('A Sylow subtotal exceeded its comparison bound')
    if upper >= 2**770 or 128 * upper * denominator >= numerator:
        raise AssertionError('The group-count estimate exceeded its comparison bound')
    print('Normal-Sylow upper bound', normal, log2(normal))
    print('Neither-normal upper bound', neither, log2(neither))
    print('Order 12582912 upper bound', upper, log2(upper))
