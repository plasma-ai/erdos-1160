"""Bound the new solvable orders with 2-part 2**17 and large odd cofactors."""

from math import log2

from order_393216 import kernel_rank_bounds


SYLOW_EXPONENT = 17
FULL_FITTING_PROFILES = {
    135: (5, 7),
    189: (5, 6),
    225: (4, 9),
}
PROPER_FITTING_PROFILES = {
    135: (192, 6, 9),
    189: (288, 5, 9),
    225: (960, 6, 3),
}


def quotient_bound(odd_part, exponent):
    full_types, full_2_exponent = FULL_FITTING_PROFILES[odd_part]
    automorphisms, proper_2_exponent, cohomology = PROPER_FITTING_PROFILES[odd_part]
    full_fitting = full_types * 2**(full_2_exponent * exponent) if exponent <= full_2_exponent else 0
    proper_fitting = 2 * cohomology * automorphisms**(exponent + 1) if exponent <= proper_2_exponent else 0
    return full_fitting + proper_fitting


def bounds():
    rank_counts = kernel_rank_bounds()
    result = {}
    for odd_part, (_, full_2_exponent) in FULL_FITTING_PROFILES.items():
        total = 0
        for rank, sylow_count in rank_counts.items():
            for exponent in range(full_2_exponent + 1):
                kernel_exponent = SYLOW_EXPONENT - exponent
                kernel_rank = min(kernel_exponent, 1 + 2**exponent * (rank - 1))
                action_bound = 2**(exponent * rank + kernel_exponent * kernel_rank)
                action_bound *= (odd_part * kernel_rank + 1)**kernel_rank
                total += sylow_count * quotient_bound(odd_part, exponent) * action_bound
        result[odd_part * 2**SYLOW_EXPONENT] = total
    return result


if __name__ == '__main__':
    upper = bounds()
    if sum(upper.values()) >= 2**820:
        raise AssertionError('The three solvable counts exceeded their combined bound')
    for order, count in upper.items():
        print('Order', order, 'upper exponent', log2(count))
    print('Aggregate upper exponent', log2(sum(upper.values())))
