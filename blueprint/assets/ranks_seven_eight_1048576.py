"""Count the rank-seven and rank-eight normal-Sylow contributions from m=22."""

from fractions import Fraction
from functools import cache
from math import comb, log2


import rank8_small_centers
from abelian_262144 import bound as abelian_frattini
from cohomology_12288 import abelian_count, gaussian, higman_lower, order_three_actions
from elementary_central_burnside import partitions
from mixed_16384 import ROWS
from radical_tensor_32768 import extension_exponent as tensor_exponent
from rank7_center128 import bound as rank_seven_center_128
from rank7_center256 import bound as rank_seven_center_256
from rank7_small_centers import per_type_bound as rank_seven_small_center
from rank8_high_centers import bound as rank_eight_high_centers
from rank_six_65536 import profiles


@cache
def extension_exponent(n, d, k, group_class, first):
    exponent = tensor_exponent(n, d, k, group_class, first)
    if n - d - k <= 1 and group_class >= 3:
        if first == 1:
            exponent = min(exponent, comb(d + 1, 2) + k)
        if first == 2:
            exponent = min(exponent, comb(d + 1, 2) + 4 * k - 5)
    return exponent


@cache
def lift_cost(n, d, k, group_class, first, target):
    if n == target:
        return 0
    tail = max((
        lift_cost(n + 1, d, k + 1, next_class, next_first, target)
        for next_class, next_first in profiles(n + 1, d, k + 1)
        if group_class <= next_class <= group_class + 1
        and first <= next_first <= first + (next_class == 2)
    ), default=-1)
    if tail < 0:
        return -1
    return extension_exponent(n, d, k, group_class, first) + tail


@cache
def elementary_center_types():
    dim = max(
        tensor_exponent(4, rank, k, group_class, first)
        for rank in range(1, 4) for k in range(5 - rank)
        for group_class, first in profiles(4, rank, k)
    )
    other_quotients = sum(ROWS[15][:2]) - 1
    assert (dim, other_quotients) == (7, 13)
    return sum(gaussian(10, r) + other_quotients * gaussian(dim, r) for r in range(7))


@cache
def rank_seven_seed():
    elementary_center = (1,) * 6
    other_small_center = max(
        rank_seven_small_center(partition)
        for size in range(1, 7) for partition in partitions(size)
        if partition != elementary_center
    )
    types = sum(ROWS[1023][:2]) - 42
    return (
        abelian_frattini(7) + rank_seven_center_128() + rank_seven_center_256()
        + types * other_small_center
        + elementary_center_types() * rank_seven_small_center(elementary_center)
    )


@cache
def rank_eight_seed():
    other_small_center = max(
        rank8_small_centers.per_type_bound(size, rank)
        for size in range(1, 7) for rank in range(1, size + 1)
        if (size, rank) != (6, 6)
    )
    types = sum(ROWS[1023][:2]) - 42
    return (
        abelian_frattini(8) + rank_eight_high_centers()
        + types * other_small_center
        + elementary_center_types() * rank8_small_centers.per_type_bound(6, 6)
    )


@cache
def ordinary_exponent(n, d):
    seed = d + 10
    return max(
        lift_cost(seed, d, k, group_class, first, n)
        for k in range(11) for group_class, first in profiles(seed, d, k)
        if (k, group_class) != (10, 3)
    )


def elementary_class_three_seed(d, first):
    first_dimension = comb(d + 1, 2)
    next_dimension = extension_exponent(d + first, d, first, 2, first)
    return gaussian(first_dimension, first) * gaussian(next_dimension, 10 - first)


def bound(n, d):
    seed = d + 10
    seed_count = {7: rank_seven_seed, 8: rank_eight_seed}[d]()
    total = seed_count * 2**ordinary_exponent(n, d)
    for group_class, first in profiles(seed, d, 10):
        if group_class == 3:
            exponent = lift_cost(seed, d, 10, group_class, first, n)
            if exponent >= 0:
                total += elementary_class_three_seed(d, first) * 2**exponent
    for abelian_order in range(seed + 1, n + 1):
        exponent = lift_cost(abelian_order, d, 0, 1, 0, n)
        if exponent >= 0:
            total += abelian_count(abelian_order, d) * 2**exponent
    return total


def bounds(n=20):
    return {d: bound(n, d) for d in (7, 8)}


def higman_parameters(m):
    return max(
        (higman_lower(d, m - d) for d in range(1, m)),
        key=lambda ratio: Fraction(*ratio),
    )


if __name__ == '__main__':
    assert (ordinary_exponent(20, 7), ordinary_exponent(20, 8)) == (225, 171)
    for n in range(20, 27):
        contributions = tuple(
            count * (2**d + order_three_actions(d)) for d, count in bounds(n).items()
        )
        numerator, denominator = higman_parameters(n + 2)
        total = sum(contributions)
        assert 4 * total * denominator < numerator
        if n == 20:
            assert total < 2**577
        print('m', n + 2, 'individual exponents', tuple(map(log2, contributions)),
              'combined exponent', log2(total), 'lower exponent',
              log2(numerator) - log2(denominator))
