"""Bound the groups with odd parts 27 and 63 at m=22."""

from math import log2

from cohomology_12288 import gl, higman_lower, prime_part
from cofactors_5_9_27 import bound_27
from order_393216 import bound as bound_393216
from other_32768 import cohomology_bound, nontrivial, solvable_bound


def solvable_63(fitting_bound, nontrivial_bound, *, sylow_exponent=16):
    total = fitting_bound(63 * 2**sylow_exponent)

    proper_odd_factors = ((3, 1), (7, 1))
    choices = 4**2 * 12 * cohomology_bound(3, 21)
    kernel_exponent = sylow_exponent - 2
    total += choices * (
        nontrivial_bound(kernel_exponent, proper_odd_factors, 2, 2, 3)
        - nontrivial_bound(kernel_exponent, proper_odd_factors, 2, 3, 6)
    )

    full_odd_factors = ((3, 2), (7, 1))
    for quotient_exponent in (4, 5):
        kernel_exponent = sylow_exponent - quotient_exponent
        old_relations = quotient_exponent * (quotient_exponent + 1) // 2
        relations = 6 + 3 * (quotient_exponent - 3)
        total += 32**quotient_exponent * (
            nontrivial_bound(kernel_exponent, full_odd_factors, 2, 3, relations)
            - nontrivial_bound(kernel_exponent, full_odd_factors, 2, quotient_exponent, old_relations)
        )
    return total


def nonsolvable_63(group_count):
    order = 63 * 2**16
    radical = order // 168
    marked_actions = prime_part(gl(13), 7)
    total = group_count(radical) * marked_actions * radical**17
    for quotient in (336, 504):
        radical = order // quotient
        rank_cap = radical.bit_length() - 1
        total += group_count(radical) * radical**(2 * rank_cap + 4)
    return total


def main():
    from screen_4194304 import group_bound, kernels, use_m22_bounds

    numerator, denominator = higman_lower(14, 8)
    with use_m22_bounds():
        nonsolvable = nonsolvable_63(group_bound)
        result = (
            (27 * 2**17, bound_27(kernels, sylow_exponent=17, bound_trivial_quotient=bound_393216), 577),
            (63 * 2**16, solvable_63(solvable_bound, nontrivial) + nonsolvable, 551),
        )
    assert nonsolvable < 2**537
    print('Nonsolvable at 4128768', nonsolvable, log2(nonsolvable))
    for order, upper, bits in result:
        assert upper < 2**bits
        assert upper * denominator < numerator
        print(order, upper, log2(upper))


if __name__ == '__main__':
    main()
