"""Screen the solvable group-count comparison at m=18."""

from functools import cache
from math import log2


from cohomology_12288 import higman_lower
from high_rank_32768 import bounds as high_rank_bounds
from main_order_49152 import low_rank_bound
from nonsolvable_131072 import nonsolvable_bound as old_nonsolvable
from radical_tensor_32768 import rank_bound as rank_with_radical
from rank_seven_32768 import bound as rank_seven
import screen_131072 as old_screen

previous = old_screen.previous
OTHER_FITTING = old_screen.OTHER_FITTING
PRIOR_KERNELS = old_screen.kernels
PRIOR_GROUP_BOUND = old_screen.PRIOR_GROUP_BOUND


def ranks_at_order_32768():
    result = high_rank_bounds()
    result.update({d: low_rank_bound(15, d) for d in range(2, 6)})
    result[6] = rank_with_radical(15, 6)
    result[7] = rank_seven()
    return result


RANKS_AT_ORDER_32768 = ranks_at_order_32768()


@cache
def kernels(exponent, rank):
    if exponent == 15 and rank in RANKS_AT_ORDER_32768:
        return RANKS_AT_ORDER_32768[rank]
    return PRIOR_KERNELS(exponent, rank)


@cache
def group_bound(order):
    assert order < 131072
    try:
        return PRIOR_GROUP_BOUND(order)
    except ValueError:
        return old_screen.solvable_bound(order) + old_nonsolvable(order)


previous.kernels = kernels
OTHER_FITTING.kernels = kernels
OTHER_FITTING.group_bound = group_bound


def solvable_bound(order):
    return old_screen.solvable_bound(order)


def main():
    numerator, denominator = higman_lower(11, 7)
    print('Power-of-two lower exponent', log2(numerator) - log2(denominator), flush=True)
    print('Power-of-two lower bound', (numerator + denominator - 1) // denominator, flush=True)
    results = [(solvable_bound(order), order) for order in range(131073, 262144)]
    failure = sum(bound * denominator >= numerator for bound, order in results)
    print('Number of failing solvable bounds', failure)
    for bound, order in sorted(results, reverse=True)[:max(20,failure)]:
        print(order, round(log2(bound), 6), bound * denominator >= numerator)


if __name__ == '__main__':
    main()
