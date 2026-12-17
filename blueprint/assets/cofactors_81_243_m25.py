"""Bound solvable groups of orders 2**18 * 81 and 2**17 * 243."""

from math import comb, log2

from cohomology_12288 import gl, prime_part
from mixed_16384 import known
from order_393216 import kernel_rank_bounds as ranks_at_17
from order_786432 import kernel_rank_bounds as ranks_at_18


ORDERS = ((18, 4), (17, 5))
RANK_BOUNDS = {17: ranks_at_17, 18: ranks_at_18}


def quotient_bounds(sylow_exponent, odd_exponent):
    counts = [0] * (sylow_exponent + 1)
    for fitting_exponent in range(1, odd_exponent + 1):
        fitting_order = 3**fitting_exponent
        quotient_exponent = odd_exponent - fitting_exponent
        odd_quotient = 3**quotient_exponent
        relators = quotient_exponent * (quotient_exponent + 1) // 2
        extensions = fitting_order**relators
        for rank in range(1, fitting_exponent + 1):
            outer_order = 3**(rank * (fitting_exponent - rank)) * gl(rank, 3)
            if outer_order % odd_quotient:
                continue
            copies = 1 if rank in (1, fitting_exponent) else known(fitting_order)
            outer_two = prime_part(outer_order, 2)
            outer_three = prime_part(outer_order, 3)
            odd_choices = (outer_order * outer_three**(quotient_exponent - 1)
                           if quotient_exponent else 1)
            for j in range(1, min(sylow_exponent, outer_two.bit_length() - 1) + 1):
                counts[j] += copies * outer_two**j * odd_choices * extensions
    return counts


def bound(sylow_exponent=17, odd_exponent=5):
    odd_part = 3**odd_exponent
    normal_sylow_quotients = known(odd_part)
    result = 0
    quotients = quotient_bounds(sylow_exponent, odd_exponent)
    for rank, count in RANK_BOUNDS[sylow_exponent]().items():
        result += count * normal_sylow_quotients * prime_part(gl(rank, 2), 3)**odd_exponent
        for j, quotient_count in enumerate(quotients[1:], start=1):
            kernel_exponent = sylow_exponent - j
            kernel_rank = min(kernel_exponent, 1 + 2**j * (rank - 1))
            action_count = 2**(j * rank + kernel_exponent * kernel_rank)
            action_count *= comb((odd_part + 1) * kernel_rank, kernel_rank)
            result += count * quotient_count * action_count
    return result


def bounds():
    return {3**odd_exponent << sylow_exponent: bound(sylow_exponent, odd_exponent)
            for sylow_exponent, odd_exponent in ORDERS}


if __name__ == '__main__':
    upper = bounds()
    for order, value in upper.items():
        print('Order', order, 'solvable exponent', log2(value))
    print('Aggregate exponent', log2(sum(upper.values())))
    if sum(upper.values()) >= 2**861:
        raise AssertionError('The cofactor-81 and cofactor-243 subtotal exceeded its bound')
