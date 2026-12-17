"""Bound the solvable groups with cofactors 5, 9, 15, and 27 at m=20."""

from math import log2

from screen_1048576 import kernels
from cohomology_12288 import gl, higman_lower, prime_part
from order_98304 import bound as bound_98304
from other_32768 import actions, nontrivial, simple_extension
import odd_cofactor_262144 as earlier


def bound_5():
    sylow_exponent = 17
    normal_sylow = sum(
        kernels(sylow_exponent, rank) * (4**rank + prime_part(gl(rank), 5))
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
                    fixed_actions = earlier.unipotent_count(fixed_rank, 1, 2)
                else:
                    fixed_actions = gl(fixed_rank)
                moving_actions = gl(moving_rank, 16)
                lift_exponent = (
                    (fixed_rank + moving_rank + 1) * (kernel_exponent - rank)
                    + fixed_rank
                )
                neither_normal += (
                    2**(complement_exponent - 1)
                    * kernels(kernel_exponent, rank)
                    * odd_actions
                    * fixed_actions
                    * moving_actions
                    * 2**lift_exponent
                )
    return normal_sylow + neither_normal


def elementary_order_eight_bound(kernel_exponent, cofactor):
    total = 0
    for rank in range(2, kernel_exponent + 1):
        lift_choices = []
        for moving in range(2, rank + 1):
            fixed = rank - moving
            moving_maps = moving**2 // 2
            generator_lifts = (fixed + moving // 2) * (kernel_exponent - rank)
            relation_lifts = 6 * (kernel_exponent - moving)
            fixed_choices = earlier.unipotent_count(fixed, 1, 2)
            lift_choices.append(
                fixed_choices**3 * 2**(3 * (moving_maps + generator_lifts) + relation_lifts)
            )
        total += kernels(kernel_exponent, rank) * actions(rank, cofactor) * max(lift_choices)
    return total


def bound_27():
    sylow_exponent = 15
    full_odd_factors = ((3, 3),)
    full_fitting = 5 * sum(
        kernels(sylow_exponent, rank) * (actions(rank, full_odd_factors) + 32**rank)
        for rank in range(1, sylow_exponent + 1)
    )
    for quotient_exponent in (1, 2, 4, 5):
        generators = min(quotient_exponent, 3)
        relations = generators * (generators + 1) // 2
        relations += generators * (quotient_exponent - generators)
        full_fitting += 5 * 32**generators * nontrivial(
            sylow_exponent - quotient_exponent, full_odd_factors, 2, generators, relations
        )
    kernel_exponent = sylow_exponent - 3
    full_fitting += 5 * 32**2 * nontrivial(kernel_exponent, full_odd_factors, 2, 2, 5)
    full_fitting += 5 * 32**3 * elementary_order_eight_bound(kernel_exponent, full_odd_factors)

    proper_odd_factors = ((3, 2),)
    nontrivial_sl = nontrivial(sylow_exponent - 3, proper_odd_factors, 2, 2, 12)
    nontrivial_gl = nontrivial(sylow_exponent - 4, proper_odd_factors, 2, 2, 17)
    trivial_proper_fitting = 9 * 48**(sylow_exponent + 1) * bound_98304()
    return full_fitting + nontrivial_sl + nontrivial_gl + trivial_proper_fitting


def bounds():
    earlier.kernels = kernels
    result = earlier.bounds(16)
    result.update({655360: bound_5(), 884736: bound_27()})
    return result


def nonsolvable_15():
    order = 983040
    return simple_extension(order // 60, 3, 2) + simple_extension(order // 120, 5, 4)


if __name__ == '__main__':
    numerator, denominator = higman_lower(13, 7)
    nonsolvable = nonsolvable_15()
    print('Order 983040 nonsolvable upper bound', nonsolvable, log2(nonsolvable))
    for order, upper in sorted(bounds().items()):
        total = upper + (nonsolvable if order == 983040 else 0)
        assert total * denominator < numerator
        print('Order', order, 'total upper bound', total, 'log2', log2(total))
