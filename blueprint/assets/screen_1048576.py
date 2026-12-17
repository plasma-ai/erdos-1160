"""Find uncovered generic comparison orders at m=20."""

from functools import cache
from heapq import heappush, heapreplace
from math import log2

import screen_524288 as prior_screen
from cohomology_12288 import higman_lower
from nonsolvable_524288 import nonsolvable_bound as prior_nonsolvable
from order_393216 import kernel_rank_bounds

PREVIOUS_KERNELS = prior_screen.kernels
rank_counts_at_131072 = cache(kernel_rank_bounds)


@cache
def kernels(exponent, rank):
    if exponent == 17:
        return rank_counts_at_131072()[rank]
    return PREVIOUS_KERNELS(exponent, rank)


@cache
def group_bound(order):
    assert order < 524288
    try:
        return prior_screen.PRIOR_GROUP_BOUND(order)
    except ValueError:
        return prior_screen.solvable_bound(order) + prior_nonsolvable(order)


prior_screen.previous.kernels = kernels
prior_screen.OTHER_FITTING.kernels = kernels
prior_screen.OTHER_FITTING.group_bound = group_bound


def main():
    numerator, denominator = higman_lower(13, 7)
    print('m20 Higman lower exponent', log2(numerator) - log2(denominator), flush=True)
    failures = []
    largest = []
    for order in range(524289, 1048576):
        upper = prior_screen.solvable_bound(order)
        if upper * denominator >= numerator:
            failures.append((upper, order))
        if len(largest) < 12:
            heappush(largest, (upper, order))
        elif (upper, order) > largest[0]:
            heapreplace(largest, (upper, order))
    print('Generic comparison failures', len(failures), flush=True)
    for upper, order in sorted(failures, reverse=True):
        power = (order & -order).bit_length() - 1
        print('Failure', order, 'power of two', power, 'odd part', order >> power,
              'exponent', log2(upper), flush=True)
    print('Largest bounds', [(order, log2(upper)) for upper, order in sorted(largest, reverse=True)])


if __name__ == '__main__':
    main()
