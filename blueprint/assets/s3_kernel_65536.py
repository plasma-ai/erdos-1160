"""Bound the S3 extension count at order 393216 by refining transgression."""

from functools import cache
from math import comb, log2

from cohomology_12288 import (
    P_CLASS_TWO_1024, abelian_count, order_three_actions,
)
from main_order_49152 import tighter_profiles
from mixed_16384 import count_by_rank
from radical_tensor_32768 import extension_exponent
from s3_kernel_16384 import baseline_inversions


@cache
def count_extensions(n, d, moving, reflection_rank, k, group_class, first, corank_one_base):
    if k == 0 or n <= 10 or (corank_one_base and n == d + 1):
        if k == 0:
            possible_kernels = abelian_count(n, d)
        else:
            possible_kernels = count_by_rank(n, d)
            if n == 10 and (group_class != 2 or first != k):
                possible_kernels -= P_CLASS_TWO_1024[d - 1]
        return (
            possible_kernels * order_three_actions(d)
            * baseline_inversions(n, d, moving, reflection_rank)
        )

    fixed = d - 2 * moving
    j = reflection_rank
    fixed_quadratics = fixed * (fixed + 1) // 2 + moving**2
    moving_quadratics = fixed * moving + moving * (moving + 1) // 2
    quadratic_reflection_rank = j * (fixed - j) + comb(moving, 2)
    total = 0
    for width in (1, 2):
        old_n, old_k = n - width, k - width
        if old_k < 0 or old_n < d:
            continue
        for old_class, old_first in tighter_profiles(old_n, d, old_k):
            if not old_class <= group_class <= old_class + 1:
                continue
            if not old_first <= first <= old_first + (width if group_class == 2 else 0):
                continue
            exponent = extension_exponent(old_n, d, old_k, old_class, old_first)
            inflation_loss = old_n - d - old_k + old_first
            if width == 1:
                loss = max(0, 2 * moving_quadratics + quadratic_reflection_rank - inflation_loss)
                bound = max(0, exponent - loss) + fixed - 2 * j + 1
            else:
                loss = max(0, fixed_quadratics - inflation_loss)
                bound = max(0, exponent - loss) // 2
            count = count_extensions(
                old_n, d, moving, reflection_rank, old_k, old_class, old_first, corank_one_base
            )
            total += count * 2**bound
    return total


def bounds(n, *, corank_one_base=False):
    return {
        d: sum(
            count_extensions(n, d, moving, j, k, group_class, first, corank_one_base)
            for moving in range(1, d // 2 + 1)
            for j in range((d - 2 * moving) // 2 + 1)
            for k in range(n - d + 1)
            for group_class, first in tighter_profiles(n, d, k)
        )
        for d in range(2, n + 1)
    }


if __name__ == '__main__':
    counts = bounds(16)
    print([(d, round(log2(count), 6)) for d, count in counts.items()])
    total = sum(counts.values())
    assert total < 2**352
    print('Total upper bound', total)
    print('Total exponent', log2(total))
