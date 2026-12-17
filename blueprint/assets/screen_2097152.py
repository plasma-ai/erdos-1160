"""Inputs for the generic solvable-group bound at m=21."""

from functools import cache

import screen_1048576 as prior
from cofactors_5_9_15_27 import bounds as small_cofactors
from cofactors_63_81 import bound_63, bound_81
from nonsolvable_1048576 import nonsolvable_bound
from order_786432 import bound as bound_786432, kernel_rank_bounds

rank_counts_at_262144 = cache(kernel_rank_bounds)


@cache
def kernels(exponent, rank):
    if exponent == 18:
        return rank_counts_at_262144()[rank]
    return prior.kernels(exponent, rank)


@cache
def prior_dedicated():
    result = small_cofactors()
    result.update({663552: bound_81(), 786432: bound_786432(), 1032192: bound_63()})
    return result


@cache
def group_bound(order):
    if order < 524288:
        return prior.group_bound(order)
    assert order < 1048576
    if order.bit_count() == 1:
        exponent = order.bit_length() - 1
        return sum(kernels(exponent, rank) for rank in range(1, exponent + 1))
    bound = prior_dedicated().get(order)
    if bound is None:
        bound = prior.prior_screen.solvable_bound(order)
    return bound + nonsolvable_bound(order)
