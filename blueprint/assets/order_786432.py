"""Bound groups of order 786432 by Sylow structure and kernel rank."""

from cohomology_12288 import higman_lower, order_three_actions
from order_393216 import kernel_rank_bounds as prior_kernel_counts
from radical_tensor_32768 import extension_exponent
from rank_eight_262144 import bound as rank_eight
from rank_seven_262144 import bound as rank_seven
from rank_six_65536 import profiles
from ranks_9_to_17_131072 import bounds as high_rank_bounds
from s3_kernel_65536 import bounds as neither_normal_bounds


def kernel_rank_bounds():
    previous = prior_kernel_counts()
    ranks = {1: 1, 7: rank_seven(), 8: rank_eight()}
    maxima = []
    for rank in (2, 3, 4, 5, 6, 9):
        exponent = max(
            extension_exponent(17, rank, k, group_class, first)
            for k in range(18 - rank)
            for group_class, first in profiles(17, rank, k)
        )
        maxima.append(exponent)
        ranks[rank] = previous[rank] * 2**exponent
    assert maxima == [18, 33, 45, 55, 64, 85]
    ranks.update(high_rank_bounds(10))
    assert set(ranks) == set(range(1, 19))
    return ranks


def bound():
    normal_sylow = sum(
        count * (2**rank + order_three_actions(rank))
        for rank, count in kernel_rank_bounds().items()
    )
    return normal_sylow + sum(neither_normal_bounds(17, corank_one_base=True).values())


if __name__ == '__main__':
    numerator, denominator = higman_lower(13, 7)
    upper = bound()
    assert upper * denominator < numerator
    print('Order 786432 upper bound', upper)
