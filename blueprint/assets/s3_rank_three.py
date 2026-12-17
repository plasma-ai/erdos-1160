"""Check refined neither-normal Sylow bounds for odd part three."""

from functools import cache
from math import comb, log2
from unittest.mock import patch


import s3_kernel_65536 as recurrence
from cohomology_12288 import higman_lower
from radical_tensor_32768 import extension_exponent as ordinary_exponent
from rank_six_65536 import profiles


def projected_exponent(dimension, k, group_class, jacobi_rank):
    higher_loss = sum(max(0, dimension - i) for i in range(3, group_class + 1))
    return k * (dimension - 1) - jacobi_rank - higher_loss


def rank_two_excess(d, k, group_class):
    candidates = [
        projected_exponent(dimension, k, group_class, jacobi_rank)
        for dimension, jacobi_rank, third_rank in ((3, 1, 5), (4, 4, 4), (5, 9, 1))
        if dimension <= d and (group_class > 3 or k - 2 <= third_rank)
    ]
    if d >= 5 and (group_class > 3 or k == 3):
        candidates.append(k - 2)
    return max(candidates)


def rank_three_excess(d, k, group_class):
    candidates = [
        projected_exponent(dimension, k, group_class, max(1, 3 * dimension - 9))
        for dimension in range(3, min(d, 7) + 1)
    ]
    if d >= 8:
        candidates.append(4 * k - 10)
    return max(candidates)


@cache
def extension_exponent(n, d, k, group_class, first):
    original = ordinary_exponent(n, d, k, group_class, first)
    if n != d + k or group_class < 3:
        return original
    if first == 2:
        excess = rank_two_excess(d, k, group_class)
    elif first == 3:
        excess = rank_three_excess(d, k, group_class)
    else:
        return original
    return min(original, comb(d + 1, 2) + excess)


def bounds(n):
    recurrence.count_extensions.cache_clear()
    try:
        with patch.multiple(recurrence, tighter_profiles=profiles,
                            extension_exponent=extension_exponent):
            return recurrence.bounds(n, corank_one_base=True)
    finally:
        recurrence.count_extensions.cache_clear()


def main():
    ceilings = (483, 568, 667, 771, 883, 1015)
    for n, ceiling in enumerate(ceilings, start=18):
        m = n + 3
        d = (2 * m - 1) // 3
        numerator, denominator = higman_lower(d, m - d)
        total = sum(bounds(n).values())
        assert 2 ** (ceiling - 1) < total < 2**ceiling
        if m <= 25:
            assert 128 * total * denominator < numerator
        else:
            assert total * denominator > numerator
        print(f'm={m}, kernel exponent={n}, log2 bound={log2(total):.9f}')
        print(f'Exact upper bound {total}')


if __name__ == '__main__':
    main()
