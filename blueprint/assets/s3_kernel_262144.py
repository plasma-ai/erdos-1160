"""Apply the alternating-pencil bound to the existing S3 recurrence."""

from functools import cache
from math import comb, log2
from unittest.mock import patch

import s3_kernel_65536 as recurrence
from radical_tensor_32768 import extension_exponent as ordinary_exponent
from rank_six_65536 import profiles


@cache
def extension_exponent(n, d, k, group_class, first):
    exponent = ordinary_exponent(n, d, k, group_class, first)
    if n == d + k and group_class >= 3 and first == 2:
        exponent = min(exponent, comb(d + 1, 2) + 4 * k - 5)
    return exponent


def bounds(n=18):
    recurrence.count_extensions.cache_clear()
    try:
        with patch.multiple(recurrence, tighter_profiles=profiles,
                            extension_exponent=extension_exponent):
            return recurrence.bounds(n, corank_one_base=True)
    finally:
        recurrence.count_extensions.cache_clear()


if __name__ == '__main__':
    counts = bounds()
    total = sum(counts.values())
    assert 2**482 < total < 2**483
    print('Rank contributions', [(d, round(log2(count), 6)) for d, count in counts.items()])
    print('Exact upper bound', total)
    print('Upper bound exponent', log2(total))
