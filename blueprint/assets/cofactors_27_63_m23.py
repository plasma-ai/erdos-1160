"""Refine the solvable counts for odd parts 27 and 63 at m=23."""

from math import log2

from cohomology_12288 import gl, higman_lower
from cofactors_27_63_m22 import solvable_63
from cofactors_5_9_27 import bound_27
from odd_cofactor_262144 import unipotent_count
from order_786432 import bound as bound_786432
from other_32768 import actions, nontrivial, solvable_bound


def order_sixteen_rank_three_bound(kernel_exponent, odd_factors, kernel_bound):
    total = 0
    for rank in range(2, kernel_exponent + 1):
        choices = []
        for moving in range(2, rank + 1):
            fixed = rank - moving
            moving_maps = moving**2 // 2
            lifts = (fixed + moving // 2) * (kernel_exponent - rank)
            relation_lifts = 9 * (kernel_exponent - moving)
            lift_exponent = 3 * (moving_maps + lifts) + relation_lifts
            choices.append(unipotent_count(fixed, 1, 4)**3 * 2**lift_exponent)
        total += kernel_bound(kernel_exponent, rank) * actions(rank, odd_factors) * max(choices)
    return total


def solvable_27(kernel_bound, *, sylow_exponent=18, bound_trivial_quotient=bound_786432):
    total = bound_27(kernel_bound, sylow_exponent=sylow_exponent,
                     bound_trivial_quotient=bound_trivial_quotient)
    kernel_exponent = sylow_exponent - 4
    odd_factors = ((3, 3),)
    quotient_count = 32**3 // (gl(3) * 2**3)
    return total + 5 * quotient_count * (
        order_sixteen_rank_three_bound(kernel_exponent, odd_factors, kernel_bound)
        - nontrivial(kernel_exponent, odd_factors, 2, 3, 9)
    )


def main():
    from screen_8388608 import kernels, use_m23_bounds

    numerator, denominator = higman_lower(15, 8)
    with use_m23_bounds():
        result = (
            (27 * 2**18, solvable_27(kernels)),
            (63 * 2**17, solvable_63(solvable_bound, nontrivial, sylow_exponent=17)),
        )
    for order, upper in result:
        assert upper * denominator < numerator
        print(order, upper, log2(upper))
    subtotal = sum(upper for _, upper in result)
    assert 2**16 * subtotal * denominator < numerator
    print('Solvable subtotal', log2(subtotal))


if __name__ == '__main__':
    main()
