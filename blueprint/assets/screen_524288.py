"""Compare generic solvable-group bounds to the Higman lower bound at m=19."""

from functools import cache
from heapq import heapreplace, heappush
from math import log2

from cohomology_12288 import higman_lower
from nonsolvable_262144 import nonsolvable_bound as prior_nonsolvable
from order_196608 import kernel_rank_bounds
import screen_262144 as prior_screen

previous = prior_screen.previous
OTHER_FITTING = prior_screen.OTHER_FITTING
PRIOR_KERNELS = prior_screen.kernels
PRIOR_GROUP_BOUND = prior_screen.PRIOR_GROUP_BOUND
ranks_at_order_65536 = cache(kernel_rank_bounds)


@cache
def kernels(exponent, rank):
    if exponent == 16:
        return ranks_at_order_65536()[rank]
    return PRIOR_KERNELS(exponent, rank)


@cache
def group_bound(order):
    assert order < 262144
    try:
        return PRIOR_GROUP_BOUND(order)
    except ValueError:
        return prior_screen.solvable_bound(order) + prior_nonsolvable(order)


previous.kernels = kernels
OTHER_FITTING.kernels = kernels
OTHER_FITTING.group_bound = group_bound


def solvable_bound(order):
    return prior_screen.solvable_bound(order)


def main():
    numerator, denominator = higman_lower(12, 7)
    print('Power-of-two lower exponent', log2(numerator) - log2(denominator), flush=True)
    print('Power-of-two lower bound', (numerator + denominator - 1) // denominator, flush=True)
    largest = []
    failures = []
    for order in range(262145, 524288):
        bound = solvable_bound(order)
        row = (bound, order)
        if bound * denominator >= numerator:
            failures.append(row)
        if len(largest) < 16:
            heappush(largest, row)
        elif row > largest[0]:
            heapreplace(largest, row)
    print('Number of failing solvable bounds', len(failures))
    for bound, order in sorted(failures, reverse=True):
        print('Failing order', order, round(log2(bound), 6))
    for bound, order in sorted(largest, reverse=True):
        print('Largest bounds', order, round(log2(bound), 6), bound * denominator >= numerator)


if __name__ == '__main__':
    main()
