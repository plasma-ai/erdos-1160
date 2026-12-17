"""Count neither-normal groups whose order-three action moves the Frattini subgroup."""

from functools import cache
from math import log2
from sys import argv

from cohomology_12288 import higman_lower
from elementary_central_burnside import partitions
import s3_early_bridge as bridge
from s3_fixed_frattini_m30 import fixed_frattini_bound


@cache
def abelian_split(d, a, j, slack):
    if slack <= 1:
        return bridge.abelian_seed(d, a, j, slack), 0
    f = d - 2*a
    totals = [0, 0]
    for partition in partitions(slack):
        taller = len(partition)
        if taller > d:
            continue
        flags = bridge.flag_count(taller, partition)
        width = d-taller
        for b in range(a+1):
            fixed = width-2*b
            if 0 <= fixed <= f:
                choices = sum(
                    bridge.invariant_subspaces(f, j, fixed, rank)
                    for rank in range(min(j, fixed//2)+1)
                )
                totals[b < a] += flags*choices*bridge.choose(a, b)
    return tuple(value << (d*slack+f-j+slack) for value in totals)


def extend(totals, old, layer):
    fixed, moving = old
    fixed_layer, moving_layer = layer
    totals[0] += fixed*fixed_layer
    totals[1] += fixed*moving_layer + moving*(fixed_layer+moving_layer)


@cache
def chief_splits(n, d, a, j, k, group_class, first):
    totals = [0, 0]
    for width, fixed, moving in ((1, 1, 0), (2, 0, 1)):
        old_n, old_k = n-width, k-width
        if old_k < 0:
            continue
        for old_class, old_first in bridge.whole.profiles(old_n, d, old_k):
            if not old_class <= group_class <= old_class+1:
                continue
            if not old_first <= first <= old_first+(width if group_class == 2 else 0):
                continue
            old = profile_splits(old_n, d, a, j, old_k, old_class, old_first)
            exponent = bridge.module_exponent(
                old_n, d, a, j, old_k, old_class, old_first, fixed, moving, 0,
            )
            if exponent >= 0 and any(old):
                number = 2**exponent
                extend(totals, old, (number, 0) if fixed else (0, number))
    return tuple(totals)


@cache
def profile_splits(n, d, a, j, k, group_class, first):
    slack = n-d-k
    if k == 0:
        return abelian_split(d, a, j, slack)
    chief = chief_splits(n, d, a, j, k, group_class, first)
    if group_class == 2 and slack == 0:
        return tuple(map(min, zip(chief, bridge.class_two_counts(d, a, j, k), strict=True)))
    if slack > 5:
        return chief

    old_class = group_class-1
    old_first = first if old_class >= 2 else 0
    totals = [0, 0]
    for width in range(1, k-old_first+1):
        old_n, old_k = n-width, k-width
        if (old_class, old_first) not in bridge.whole.profiles(old_n, d, old_k):
            continue
        old = profile_splits(old_n, d, a, j, old_k, old_class, old_first)
        if any(old):
            layer = bridge.layer_multipliers(
                old_n, d, a, j, old_k, old_class, old_first, width,
                first if group_class == 2 else 0,
            )
            extend(totals, old, layer)
    return tuple(map(min, zip(chief, totals, strict=True)))


def rank_bound(n, d):
    return sum(
        profile_splits(n, d, a, j, k, group_class, first)[1]
        for a in range(1, d//2+1)
        for j in range((d-2*a)//2+1)
        for k in range(n-d+1)
        for group_class, first in bridge.whole.profiles(n, d, k)
    )


def rank_range(n_values, d_values, on_rank=None):
    by_order = {n: {} for n in n_values}
    for d in d_values:
        for operation in (chief_splits, profile_splits, bridge.layer_multipliers,
                          bridge.module_exponent, bridge.relative_dimensions):
            operation.cache_clear()
        for n in by_order:
            if d <= n:
                by_order[n][d] = rank_bound(n, d)
        if on_rank:
            on_rank(d, by_order)
    return by_order


def bound(m):
    n = m-3
    return fixed_frattini_bound(m) + sum(rank_range((n,), range(2, n+1))[n].values())


def main():
    start = int(argv[1]) if len(argv) > 1 else 36
    end = int(argv[2]) if len(argv) > 2 else start
    low_rank = int(argv[3]) if len(argv) > 3 else 2
    high_rank = int(argv[4]) if len(argv) > 4 else end-3

    def report_rank(rank, partial):
        print('rank', rank, [(n+3, round(log2(rows[rank]), 6))
              for n, rows in partial.items() if rows.get(rank)], flush=True)

    totals = rank_range(range(start-3, end-2), range(low_rank, high_rank+1), report_rank)
    for n, by_rank in totals.items():
        m = n+3
        d = (2*m-1)//3
        numerator, denominator = higman_lower(d, m-d)
        total = fixed_frattini_bound(m) + sum(by_rank.values())
        ratio = log2(total*denominator)-log2(numerator)
        print(m, round(log2(total), 9), round(ratio, 9), flush=True)


if __name__ == '__main__':
    main()
