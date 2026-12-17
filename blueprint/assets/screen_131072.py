"""Screen candidate group-count bounds at m=17."""

from functools import cache
from math import log2

import fitting_65536 as previous
from cohomology_12288 import higman_lower
from main_order_49152 import low_rank_bound, upper_rank_eight
from corank_five_bounds import bounds as ranks_nine_to_eleven
from nonsolvable_65536 import nonsolvable_bound as previous_nonsolvable_bound
from rank_seven_16384 import bound as rank_seven_bound


def ranks_at_order_16384():
    """Use the dedicated m=16 bound for each of the middle ranks."""
    bounds = ranks_nine_to_eleven()
    bounds.update({7: rank_seven_bound(), 8: upper_rank_eight()})
    bounds.update({d: low_rank_bound(14, d) for d in range(2, 7)})
    return bounds


RANKS_AT_ORDER_16384 = ranks_at_order_16384()
PRIOR_KERNELS = previous.kernels
PRIOR_GROUP_BOUND = previous.group_bound
OTHER_FITTING = previous.fitting

@cache
def kernels(exponent, rank):
    if exponent == 14 and rank in RANKS_AT_ORDER_16384:
        return RANKS_AT_ORDER_16384[rank]
    return PRIOR_KERNELS(exponent, rank)


@cache
def group_bound(order):
    """Only proper divisors call this routine in the new orders."""
    assert order <= 65535
    try:
        return PRIOR_GROUP_BOUND(order)
    except ValueError:
        return min(previous.bound(order), previous.minimal_normal_bound(order)) + (
            previous_nonsolvable_bound(order)
        )


previous.kernels = kernels
OTHER_FITTING.kernels = kernels
OTHER_FITTING.group_bound = group_bound


def solvable_bound(order):
    return min(previous.bound(order), previous.minimal_normal_bound(order))


def main():
    d, w = 11, 6
    numerator, denominator = higman_lower(d, w)
    print('Power-of-two lower exponent', log2(numerator) - log2(denominator))
    print('Power-of-two lower bound', (numerator + denominator - 1) // denominator)
    results = [(solvable_bound(order), order) for order in range(65537, 131072)]
    print('Solvable cases failing exact comparison')
    for bound, order in sorted(results, reverse=True)[:20]:
        print(order, round(log2(bound), 6), bound * denominator >= numerator)


if __name__ == '__main__':
    main()
