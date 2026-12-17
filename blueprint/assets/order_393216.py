"""Bound groups of order 393216 by Sylow structure and kernel rank."""

from cohomology_12288 import higman_lower, order_three_actions
from central_quotient_131072 import bounds as low_rank_bounds
from ranks_9_to_17_131072 import bounds as high_rank_bounds
from s3_kernel_65536 import bounds as neither_normal_bounds


def kernel_rank_bounds():
    ranks = low_rank_bounds()
    ranks.update(high_rank_bounds())
    assert set(ranks) == set(range(1, 18))
    return ranks


def bound():
    normal_sylow = sum(
        count * (2**rank + order_three_actions(rank))
        for rank, count in kernel_rank_bounds().items()
    )
    return normal_sylow + sum(neither_normal_bounds(16).values())


if __name__ == '__main__':
    numerator, denominator = higman_lower(12, 7)
    upper = bound()
    assert upper * denominator < numerator
    print('Order 393216 upper bound', upper)
