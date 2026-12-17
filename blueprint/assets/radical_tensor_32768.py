"""Strengthen the rank-six central extension count at order 32768."""

from functools import cache

from cohomology_12288 import P_CLASS_TWO_1024, RANK_COUNTS_1024, abelian_count, order_three_actions
from main_order_49152 import tighter_profiles
from tensor_kernel_bounds import tensor_extension_exponent


def extension_exponent(n, d, k, group_class, first):
    bound = tensor_extension_exponent(n, d, k, group_class, first)
    if n == d + k and group_class >= 3 and first == 1:
        bound = min(bound, d * (d + 1) // 2 + k)
    return bound


@cache
def descendants(n, d, k, group_class, first, steps):
    if steps == 0:
        return 0
    tails = [
        descendants(n + 1, d, k + 1, new_class, new_first, steps - 1)
        for new_class, new_first in tighter_profiles(n + 1, d, k + 1)
        if group_class <= new_class <= group_class + 1
        and first <= new_first <= first + (new_class == 2)
    ]
    if not tails:
        return 0
    return extension_exponent(n, d, k, group_class, first) + max(tails)


def rank_bound(n, d):
    total = sum(
        abelian_count(j, d) * 2**descendants(j, d, 0, 1, 0, n - j)
        for j in range(max(10, d), n + 1)
    )
    elementary_count = P_CLASS_TWO_1024[d - 1]
    for elementary, count in (
        (True, elementary_count), (False, RANK_COUNTS_1024[d - 1] - elementary_count),
    ):
        exponents = [
            descendants(10, d, k, group_class, first, n - 10)
            for k in range(1, 11 - d)
            for group_class, first in tighter_profiles(10, d, k, elementary)
        ]
        if exponents:
            total += count * 2**max(exponents)
    return total


if __name__ == '__main__':
    degree = 6
    groups = rank_bound(15, degree)
    weighted = groups * (2**degree + order_three_actions(degree))
    assert weighted < 2**241
    print('Rank-six kernel count', groups)
    print('Rank-six normal-Sylow upper bound', weighted)
