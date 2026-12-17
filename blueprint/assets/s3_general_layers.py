"""Count non-elementary last lower central layers in the S3 recurrence."""

from functools import cache
from math import comb, log2
from unittest.mock import patch

import s3_whole_layers as whole
from cohomology_12288 import order_three_actions
from s3_rank_three import rank_three_excess

earlier_exponent = whole.extension_exponent


@cache
def extension_exponent(n, d, k, group_class, first):
    upper = earlier_exponent(n, d, k, group_class, first)
    slack = n-d-k
    if slack <= 1 or group_class < 3 or first > 3:
        return upper

    candidates = []
    for layer_ranks in range(first+group_class-2, k+1):
        if first == 1:
            excess = layer_ranks
        elif first == 2:
            excess = 4*layer_ranks-5
        else:
            excess = rank_three_excess(d, layer_ranks, group_class)
        candidates.append(excess+(slack-1)*(k-layer_ranks))
    return min(upper, comb(d+1, 2)+comb(slack, 2)+max(candidates))


@cache
def layer_multiplier(width, trivial_exponent, moving_exponent):
    total = whole.layer_multiplier(width, trivial_exponent, moving_exponent)
    if width > 1:
        module_count = order_three_actions(width-1) * 2**((width+1)*(width-1))
        excess = max(width*trivial_exponent,
                     width//2*moving_exponent + width%2*trivial_exponent)
        total += module_count * 2**excess
    return total


@cache
def count_profile(n, d, a, j, k, group_class, first, corank_one_base):
    if n <= d+k+1:
        return whole.count_profile(n, d, a, j, k, group_class, first, corank_one_base)
    ordinary = whole.ordinary_count(n, d, a, j, k, group_class, first, corank_one_base)
    if group_class < 2:
        return ordinary

    old_class = group_class-1
    old_first = first if old_class >= 2 else 0
    total = 0
    for width in range(1, k-old_first+1):
        old_n, old_k = n-width, k-width
        if (old_class, old_first) not in whole.profiles(old_n, d, old_k):
            continue
        old_count = count_profile(old_n, d, a, j, old_k, old_class, old_first,
                                  corank_one_base)
        if old_count:
            exponents = whole.simple_exponents(old_n, d, a, j, old_k, old_class, old_first)
            total += old_count * layer_multiplier(width, *exponents)
    return min(ordinary, total)


def bounds(n):
    caches = whole.ordinary_count, whole.count_profile, count_profile
    result = {}
    try:
        with patch.object(whole, 'extension_exponent', extension_exponent), patch.multiple(
                            whole.recurrence, extension_exponent=extension_exponent,
                            tighter_profiles=whole.profiles, count_extensions=count_profile):
            for d in range(2, n+1):
                for function in caches:
                    function.cache_clear()
                result[d] = sum(
                    count_profile(n, d, a, j, k, group_class, first, True)
                    for a in range(1, d//2+1)
                    for j in range((d-2*a)//2+1)
                    for k in range(n-d+1)
                    for group_class, first in whole.profiles(n, d, k)
                )
    finally:
        for function in caches:
            function.cache_clear()
    return result


def main():
    expected = (1573, 1762, 1966, 2189, 2426)
    for n, ceiling in enumerate(expected, start=27):
        m = n+3
        d = (2*m-1)//3
        numerator, denominator = whole.higman_lower(d, m-d)
        total = sum(bounds(n).values())
        assert 2**(ceiling-1) < total < 2**ceiling
        if m <= 33:
            assert 2 * denominator * total < numerator
        else:
            assert denominator * total > numerator
        print(f'm={m} upper exponent={log2(total):.9f} '
              f'lower exponent={log2(numerator)-log2(denominator):.9f} '
              f'ratio floor={numerator//(denominator*total)}', flush=True)


if __name__ == '__main__':
    main()
