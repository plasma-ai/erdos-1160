"""Count class-three seeds with both lower commutator layers of width five."""

from functools import cache
from math import comb, log2

import rank_three_pivot_m30
import rank_two_common_kernel_m30
from class_three_rank_action_m26 import action_counts


@cache
def bound(rank):
    """Bound the profile with elementary abelianization and (k,c,f)=(10,3,5)."""
    exterior = comb(rank, 2)
    higher = sum(
        images * 2**((10 - deviation) * exterior
                     + rank * (10 - deviation - abs(squares - deviation)))
        for deviation, images in action_counts(rank, 5, 5).items()
        if deviation >= 4
        for squares in range(6)
    )
    return rank_two_common_kernel_m30.bound(rank) + rank_three_pivot_m30.bound(rank) + higher


if __name__ == '__main__':
    for rank, ceiling in ((12, 633), (13, 723)):
        total = bound(rank)
        if total >= 2**ceiling:
            raise AssertionError('The two width-five layers exceeded their comparison allowance')
        print('Kernel rank and seed exponent', rank, log2(total))
