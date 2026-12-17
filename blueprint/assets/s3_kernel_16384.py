"""Count S3 extensions one elementary chief factor of the kernel at a time."""

from functools import cache
from math import comb, log2

from cohomology_12288 import (
    P_CLASS_TWO_1024, abelian_count, gaussian, gl, order_three_actions,
)
from main_order_49152 import tighter_profiles
from mixed_16384 import count_by_rank
from tensor_kernel_bounds import tensor_extension_exponent


def baseline_inversions(n, d, moving, reflection_rank):
    fixed = d - 2 * moving
    j = reflection_rank
    beta_on_fixed = gaussian(fixed, j) * gaussian(fixed - j, j) * gl(j)
    beta_on_moving = gl(moving, 4) // gl(moving)
    y_on_fixed = 2**(fixed - j)
    return (
        beta_on_fixed * beta_on_moving * y_on_fixed
        * 2**((fixed + moving + 1) * (n - d))
    )


@cache
def count_extensions(n, d, moving, reflection_rank, k, group_class, first):
    if k == 0 or n <= 10:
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
        slack = old_n - d
        for old_class, old_first in tighter_profiles(old_n, d, old_k):
            if not old_class <= group_class <= old_class + 1:
                continue
            if not old_first <= first <= old_first + (width if group_class == 2 else 0):
                continue
            exponent = tensor_extension_exponent(old_n, d, old_k, old_class, old_first)
            if width == 1:
                loss = max(0, 2 * moving_quadratics + quadratic_reflection_rank - slack)
                bound = max(0, exponent - loss) + fixed - 2 * j + 1
            else:
                loss = max(0, fixed_quadratics - slack)
                bound = max(0, exponent - loss) // 2
            count = count_extensions(
                old_n, d, moving, reflection_rank, old_k, old_class, old_first
            )
            total += count * 2**bound
    return total


def bounds(n):
    return {
        d: sum(
            count_extensions(n, d, moving, j, k, group_class, first)
            for moving in range(1, d // 2 + 1)
            for j in range((d - 2 * moving) // 2 + 1)
            for k in range(n - d + 1)
            for group_class, first in tighter_profiles(n, d, k)
        )
        for d in range(2, n + 1)
    }


if __name__ == '__main__':
    counts = bounds(14)
    print([(d, round(log2(count), 6)) for d, count in counts.items()])
    print('Total exponent', log2(sum(counts.values())))
