"""Use the third lower-central layer to bound rank-six groups of order 65536."""

from functools import cache

from screen_262144 import kernels
from cohomology_12288 import P_CLASS_TWO_1024, RANK_COUNTS_1024, abelian_count
from main_order_49152 import tighter_profiles
from radical_tensor_32768 import extension_exponent


@cache
def profiles(n, d, k, elementary=False):
    return tuple(
        (group_class, first)
        for group_class, first in tighter_profiles(n, d, k, elementary)
        if not (n == d + k and group_class == 3 and first == 2 and k > 7)
    )


@cache
def descendants(n, d, k, group_class, first, steps):
    if steps == 0:
        return 0
    tails = [
        descendants(n + 1, d, k + 1, child_class, child_first, steps - 1)
        for child_class, child_first in profiles(n + 1, d, k + 1)
        if group_class <= child_class <= group_class + 1
        and first <= child_first <= first + (child_class == 2)
    ]
    return extension_exponent(n, d, k, group_class, first) + max(tails) if tails else 0


def bound():
    n, d = 16, 6
    total = sum(
        abelian_count(j, d) * 2**descendants(j, d, 0, 1, 0, n - j)
        for j in range(10, n + 1)
    )
    elementary_count = P_CLASS_TWO_1024[d - 1]
    for elementary, count in (
        (True, elementary_count), (False, RANK_COUNTS_1024[d - 1] - elementary_count),
    ):
        exponents = [
            descendants(10, d, k, group_class, first, n - 10)
            for k in range(1, 11 - d)
            for group_class, first in profiles(10, d, k, elementary)
        ]
        if exponents:
            total += count * 2**max(exponents)
    return total


if __name__ == '__main__':
    value = bound()
    assert value * 145 < 2**293
    print('Rank six kernel upper bound', value)
