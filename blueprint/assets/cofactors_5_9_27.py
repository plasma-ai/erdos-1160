"""Exact upper bounds for the cofactors five, nine, and twenty-seven."""

from functools import cache
from math import log2

import odd_cofactor_262144 as odd_cofactors
from cohomology_12288 import gl, higman_lower, prime_part
from cofactors_15_45 import small_cofactor_bound
from cofactors_5_9_15_27 import elementary_order_eight_bound
from order_196608 import bound as bound_196608
from order_786432 import kernel_rank_bounds
from other_32768 import actions, nontrivial
from screen_1048576 import kernels as previous_kernels


rank_counts_at_262144 = cache(kernel_rank_bounds)


def kernels(exponent, rank):
    if exponent == 18:
        return rank_counts_at_262144()[rank]
    return previous_kernels(exponent, rank)


def bound_5(kernel_bound=kernels, *, sylow_exponent=18):
    normal_sylow = sum(
        kernel_bound(sylow_exponent, rank) * (4**rank + prime_part(gl(rank), 5))
        for rank in range(1, sylow_exponent + 1)
    )
    neither_normal = 0
    for complement_exponent in (1, 2):
        kernel_exponent = sylow_exponent - complement_exponent
        for rank in range(4, kernel_exponent + 1):
            odd_actions = prime_part(gl(rank), 5)
            for moving_rank in range(1, rank // 4 + 1):
                fixed_rank = rank - 4 * moving_rank
                if complement_exponent == 1:
                    fixed_actions = odd_cofactors.unipotent_count(fixed_rank, 1, 2)
                else:
                    fixed_actions = gl(fixed_rank)
                moving_actions = gl(moving_rank, 16)
                lift_exponent = (
                    (fixed_rank + moving_rank + 1) * (kernel_exponent - rank)
                    + fixed_rank
                )
                neither_normal += (
                    2**(complement_exponent - 1)
                    * kernel_bound(kernel_exponent, rank)
                    * odd_actions
                    * fixed_actions
                    * moving_actions
                    * 2**lift_exponent
                )
    return normal_sylow + neither_normal


def bound_9(kernel_bound=kernels):
    return small_cofactor_bound(9, 17, kernel_bound)


def bound_27(kernel_bound=kernels, *, sylow_exponent=16, bound_trivial_quotient=bound_196608):
    full_odd_factors = ((3, 3),)
    full_fitting = 5 * sum(
        kernel_bound(sylow_exponent, rank) * (actions(rank, full_odd_factors) + 32**rank)
        for rank in range(1, sylow_exponent + 1)
    )
    for quotient_exponent in range(1, 6):
        kernel_exponent = sylow_exponent - quotient_exponent
        for generators in range(1, min(quotient_exponent, 3) + 1):
            frattini_lifts = 2**((quotient_exponent - generators) * generators)
            tuples_per_subgroup = gl(generators) * frattini_lifts
            quotient_count = 32**generators // tuples_per_subgroup
            if quotient_exponent == generators == 3:
                extensions = elementary_order_eight_bound(kernel_exponent, full_odd_factors)
            else:
                relations = generators * (generators + 1) // 2
                relations += generators * (quotient_exponent - generators)
                extensions = nontrivial(kernel_exponent, full_odd_factors, 2, generators, relations)
            full_fitting += 5 * quotient_count * extensions

    proper_odd_factors = ((3, 2),)
    nontrivial_sl = nontrivial(sylow_exponent - 3, proper_odd_factors, 2, 2, 12)
    nontrivial_gl = nontrivial(sylow_exponent - 4, proper_odd_factors, 2, 2, 17)
    trivial_proper_fitting = 9 * 48**(sylow_exponent + 1) * bound_trivial_quotient()
    return full_fitting + nontrivial_sl + nontrivial_gl + trivial_proper_fitting


def bounds(kernel_bound=kernels):
    return {5 * 2**18: bound_5(kernel_bound), 9 * 2**17: bound_9(kernel_bound),
            27 * 2**16: bound_27(kernel_bound)}


if __name__ == '__main__':
    numerator, denominator = higman_lower(13, 8)
    result = bounds()
    for order, upper in sorted(result.items()):
        assert upper * denominator < numerator
        print(order, upper, log2(upper))
    subtotal = sum(result.values())
    assert subtotal * denominator < numerator
    print('Subtotal', subtotal, log2(subtotal))
