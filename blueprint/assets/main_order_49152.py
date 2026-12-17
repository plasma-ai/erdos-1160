"""Check the largest mixed order in the m=16 interval."""

from functools import cache

from cohomology_12288 import (
    P_CLASS_TWO_1024, RANK_COUNTS_1024, abelian_count, higman_lower,
    inversion_pairs, order_three_actions, profiles,
)
from corank_five_bounds import bounds as ranks_nine_to_eleven
from corank_four_bounds import elementary_action_subgroup_bound
from corank_six_bounds import upper_rank_eight
from elementary_central_burnside import gaussian
from marked_kernel_bounds import s3_bound
from rank_seven_16384 import bound as rank_seven
from tensor_kernel_bounds import kernel_bound, tensor_extension_exponent


@cache
def tighter_profiles(n, d, k, elementary=False):
    slack = n - k - d
    return tuple(
        (group_class, first) for group_class, first in profiles(n, d, k, elementary)
        if (group_class != 2 or k <= first * (1 + slack // 2))
        and (group_class != 3 or first != 1 or k <= 3 * (1 + slack // 2))
    )


@cache
def descendants(n, d, k, group_class, first, steps):
    if steps == 0:
        return 0
    extension_exponent = tensor_extension_exponent(n, d, k, group_class, first)
    tails = [
        descendants(n + 1, d, k + 1, new_class, new_first, steps - 1)
        for new_class, new_first in tighter_profiles(n + 1, d, k + 1)
        if group_class <= new_class <= group_class + 1
        and first <= new_first <= first + (new_class == 2)
    ]
    return extension_exponent + max(tails) if tails else 0


def low_rank_bound(n, d):
    terminal_sum = sum(
        abelian_count(j, d) * 2**descendants(j, d, 0, 1, 0, n - j)
        for j in range(max(10, d), n + 1)
    )
    elementary_counts = P_CLASS_TWO_1024[d - 1]
    counts = (elementary_counts, RANK_COUNTS_1024[d - 1] - elementary_counts)
    for elementary, count in zip((True, False), counts, strict=True):
        exponents = [
            descendants(10, d, k, group_class, first, n - 10)
            for k in range(1, 11 - d)
            for group_class, first in tighter_profiles(10, d, k, elementary)
        ]
        if exponents:
            terminal_sum += count * 2**max(exponents)
    return terminal_sum


def rank_ten_s3():
    d = 10
    n = 13
    inversion_counts = [inversion_pairs(n, d, moving) for moving in range(1, d // 2 + 1)]
    action_bound = elementary_action_subgroup_bound(3)
    other_kernels = action_bound * (2**100 + 2 * 2**110 + 2 * 2**55)
    other_marked = other_kernels * order_three_actions(d) * max(inversion_counts)
    central_marked = 0
    for moving, inversions in enumerate(inversion_counts, start=1):
        fixed = d - 2 * moving
        u0 = fixed * (fixed + 1) // 2 + moving**2
        u1 = fixed * moving + moving * (moving + 1) // 2
        invariant_kernels = gaussian(u0, 3, 2) + gaussian(u0, 1, 2) * gaussian(u1, 1, 4)
        central_marked += invariant_kernels * inversions
    return other_marked + central_marked


def normal_sylow_bound(rank_eight):
    higher = ranks_nine_to_eleven()
    higher.update({7: rank_seven(), 8: rank_eight})
    total = 0
    for d in range(1, 15):
        if d in higher:
            bound = higher[d]
        elif 2 <= d <= 6:
            bound = low_rank_bound(14, d)
        else:
            bound = kernel_bound(14, d)
        total += bound * (2**d + order_three_actions(d))
    return total


def main():
    normal = normal_sylow_bound(upper_rank_eight())
    nonnormal = s3_bound(13)
    nonnormal[10] = rank_ten_s3()
    neither_normal = sum(nonnormal.values())
    upper = normal + neither_normal
    numerator, denominator = higman_lower(10, 6)
    assert upper * denominator < numerator
    print('Normal Sylow upper bound', normal)
    print('Neither Sylow normal upper bound', neither_normal)
    print('Order 49152 upper bound', upper)
    print('Order 65536 lower bound', (numerator + denominator - 1) // denominator)


if __name__ == '__main__':
    main()
